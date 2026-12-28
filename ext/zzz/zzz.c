#include <ruby.h>
#include <ruby/thread.h>
#include <ruby/encoding.h>
#include <z3.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>

/*
 * Memory model
 *
 * Contexts are created with Z3_mk_context_rc, so every Z3 object a Ruby object
 * wraps holds one Z3 reference, taken right after the call that returned it
 * (Z3 may free an unreferenced result on the very next call) and dropped when
 * the wrapper is garbage collected.
 *
 * The Z3 context itself is freed once its Zzz::Context and every wrapper made
 * in it have been freed. GC frees objects in no particular order, so this is
 * counted here rather than left to marking: a wrapper's free function must
 * still be able to call Z3_dec_ref on its context.
 *
 * Threads
 *
 * A Z3 context is not thread safe, and long calls (Solver#check and friends)
 * run without the GVL. While one does, its context is "busy": other threads
 * wanting the context wait on its mutex, and wrappers freed by GC in the
 * meantime are queued and released when the call returns. Z3_interrupt, which
 * Z3 does allow from another thread, is the unblocking function, so Ctrl-C,
 * Thread#raise, Thread#kill and Timeout all stop a solve.
 *
 * Errors
 *
 * No Z3 error handler is installed. Every call is followed by a check of the
 * context's error code, and the error is raised from here, never from inside Z3.
 */

/*
 * Z3 before 4.8.15 (4.8.12 is what Debian 12 and Ubuntu 22.04 and 24.04 ship)
 * lacks some calls; these stand in for them. Each returns its result
 * unreferenced like the call it replaces, or NULL with the error code set.
 */

#ifndef HAVE_Z3_MK_RE_DIFF
static Z3_ast
compat_mk_re_diff(Z3_context c, Z3_ast a, Z3_ast b)
{
    Z3_ast nb = Z3_mk_re_complement(c, b);
    if (Z3_get_error_code(c) != Z3_OK) return NULL;
    Z3_inc_ref(c, nb);
    Z3_ast args[2] = { a, nb };
    Z3_ast r = Z3_mk_re_intersect(c, 2, args);
    Z3_error_code e = Z3_get_error_code(c);
    Z3_dec_ref(c, nb); /* r refers to nb, and stays alive as Z3's last result */
    if (e != Z3_OK) { Z3_set_error(c, e); return NULL; }
    return r;
}
#define Z3_mk_re_diff compat_mk_re_diff
#endif

#ifndef HAVE_Z3_MK_RE_POWER
static Z3_ast
compat_mk_re_power(Z3_context c, Z3_ast re, unsigned n)
{
    /* Z3_mk_re_loop takes a high bound of 0 to mean unbounded */
    if (n == 0) {
        Z3_ast empty = Z3_mk_string(c, "");
        if (Z3_get_error_code(c) != Z3_OK) return NULL;
        return Z3_mk_seq_to_re(c, empty);
    }
    return Z3_mk_re_loop(c, re, n, n);
}
#define Z3_mk_re_power compat_mk_re_power
#endif

#ifndef HAVE_Z3_MK_RE_ALLCHAR
/* No constructor for it, but the SMT-LIB parser knows re.allchar */
static Z3_ast
compat_mk_re_allchar(Z3_context c, Z3_sort re)
{
    Z3_sort seq = Z3_get_re_sort_basis(c, re);
    if (Z3_get_error_code(c) != Z3_OK) return NULL;
    if (!Z3_is_string_sort(c, seq)) {
        Z3_set_error(c, Z3_INVALID_ARG);
        return NULL;
    }
    Z3_ast_vector v = Z3_parse_smtlib2_string(c, "(assert (= re.allchar re.allchar))", 0, NULL, NULL, 0, NULL, NULL);
    if (Z3_get_error_code(c) != Z3_OK) return NULL;
    Z3_ast_vector_inc_ref(c, v);
    Z3_ast eq = Z3_ast_vector_get(c, v, 0);
    Z3_ast r = Z3_get_app_arg(c, Z3_to_app(c, eq), 0);
    Z3_error_code e = Z3_get_error_code(c);
    Z3_ast_vector_dec_ref(c, v); /* r stays alive as Z3's last result */
    if (e != Z3_OK) { Z3_set_error(c, e); return NULL; }
    return r;
}
#define Z3_mk_re_allchar compat_mk_re_allchar
#endif

#ifndef HAVE_Z3_MK_U32STRING
/* Z3_mk_string reads \u{...} escapes; everything else is taken byte by byte */
static Z3_ast
compat_mk_u32string(Z3_context c, unsigned len, const unsigned *chars)
{
    char *s = malloc((size_t)len * 12 + 1), *p = s;
    if (!s) {
        Z3_set_error(c, Z3_MEMOUT_FAIL);
        return NULL;
    }
    for (unsigned i = 0; i < len; i++) {
        if (chars[i] >= 0x20 && chars[i] < 0x7f && chars[i] != '\\')
            *p++ = (char)chars[i];
        else
            p += sprintf(p, "\\u{%x}", chars[i]);
    }
    *p = '\0';
    Z3_ast r = Z3_mk_string(c, s);
    free(s);
    return r;
}
#define Z3_mk_u32string compat_mk_u32string
#endif

#ifndef HAVE_Z3_GET_STRING_CONTENTS
static unsigned
compat_get_string_length(Z3_context c, Z3_ast s)
{
    Z3_ast len = Z3_simplify(c, Z3_mk_seq_length(c, s));
    unsigned n = 0;
    if (Z3_get_error_code(c) == Z3_OK) Z3_get_numeral_uint(c, len, &n);
    return n;
}
#define Z3_get_string_length compat_get_string_length

/*
 * Z3_get_lstring gives one byte per character when they all fit in one.
 * Otherwise it and Z3_get_string escape the wider ones as \u{...} but leave
 * backslashes alone, which is only unambiguous a character at a time.
 */
static void
compat_get_string_contents(Z3_context c, Z3_ast s, unsigned len, unsigned *out)
{
    unsigned n;
    Z3_char_ptr bytes = Z3_get_lstring(c, s, &n);
    if (Z3_get_error_code(c) != Z3_OK) return;
    if (n == len) {
        for (unsigned i = 0; i < len; i++) out[i] = (unsigned char)bytes[i];
        return;
    }
    Z3_sort int_sort = Z3_mk_int_sort(c);
    Z3_inc_ref(c, Z3_sort_to_ast(c, int_sort));
    for (unsigned i = 0; i < len; i++) {
        Z3_ast at = Z3_simplify(c, Z3_mk_seq_at(c, s, Z3_mk_unsigned_int(c, i, int_sort)));
        if (Z3_get_error_code(c) != Z3_OK) break;
        Z3_string ch = Z3_get_string(c, at);
        if (Z3_get_error_code(c) != Z3_OK) break;
        out[i] = ch[0] == '\\' && ch[1] == 'u' ? (unsigned)strtoul(ch + 3, NULL, 16) : (unsigned char)ch[0];
    }
    Z3_error_code e = Z3_get_error_code(c);
    Z3_dec_ref(c, Z3_sort_to_ast(c, int_sort));
    if (e != Z3_OK) Z3_set_error(c, e);
}
#define Z3_get_string_contents compat_get_string_contents
#endif

typedef enum { ZK_AST, ZK_SOLVER, ZK_MODEL, ZK_OPTIMIZE } zkind;

typedef struct {
    zkind kind;
    void *ptr;
} pending_ref;

typedef struct {
    Z3_context ctx;
    long refs;
    int busy;
    VALUE mutex;
    pending_ref *pending;
    size_t npending, cpending;
} zctx;

typedef struct {
    zctx *z;
} context_data;

/*
 * What a fresh Z3 context keeps resident (measured on 4.13 and 5.3; it mallocs
 * about 17 MB but touches only this much). The Ruby object holding it is tiny,
 * so without telling the GC, dropped contexts pile up between collections.
 */
#define CONTEXT_MEMORY (4 * 1024 * 1024)

/* Z3 contexts not yet deleted; changed only with the GVL held */
static long live_contexts;

typedef struct {
    zctx *z;
    VALUE context;
    zkind kind;
    void *ptr;
} zobj;

static VALUE mZzz, mNative, cContext, cExpr, cBoolExpr, cIntExpr, cRealExpr,
    cBitVecExpr, cArrayExpr, cStringExpr, cSeqExpr, cDatatypeExpr, cRegexExpr, cSort,
    cDatatypeSort, cFuncDecl, cSolver, cOptimize, cModel, eError, eSortError, eParseError;

/* Context lifetime */

static void
dec_ref_kind(zctx *z, zkind kind, void *ptr)
{
    switch (kind) {
      case ZK_AST: Z3_dec_ref(z->ctx, (Z3_ast)ptr); break;
      case ZK_SOLVER: Z3_solver_dec_ref(z->ctx, (Z3_solver)ptr); break;
      case ZK_MODEL: Z3_model_dec_ref(z->ctx, (Z3_model)ptr); break;
      case ZK_OPTIMIZE: Z3_optimize_dec_ref(z->ctx, (Z3_optimize)ptr); break;
    }
}

static void
zctx_unref(zctx *z, long n)
{
    z->refs -= n;
    if (z->refs == 0) {
        Z3_del_context(z->ctx);
        live_contexts--;
        rb_gc_adjust_memory_usage(-CONTEXT_MEMORY);
        free(z->pending);
        free(z);
    }
}

static void
flush_pending(zctx *z)
{
    size_t n = z->npending;
    if (n == 0) return;
    for (size_t i = 0; i < n; i++) {
        dec_ref_kind(z, z->pending[i].kind, z->pending[i].ptr);
    }
    z->npending = 0;
    /* The caller holds a reference too, so this never frees the context */
    zctx_unref(z, (long)n);
}

/* Called from GC, so no Ruby allocation */
static void
release(zctx *z, zkind kind, void *ptr)
{
    if (z->busy) {
        if (z->npending == z->cpending) {
            size_t c = z->cpending ? z->cpending * 2 : 64;
            pending_ref *p = realloc(z->pending, c * sizeof(pending_ref));
            if (!p) return; /* leak the object rather than race the busy thread */
            z->pending = p;
            z->cpending = c;
        }
        z->pending[z->npending].kind = kind;
        z->pending[z->npending].ptr = ptr;
        z->npending++;
        return;
    }
    dec_ref_kind(z, kind, ptr);
    zctx_unref(z, 1);
}

/* Wait until no other thread is inside Z3 with this context */
static void
zenter(zctx *z)
{
    while (z->busy) {
        rb_mutex_lock(z->mutex);
        rb_mutex_unlock(z->mutex);
    }
    if (z->npending) flush_pending(z);
}

/* Errors */

static VALUE
error_class_for(Z3_error_code code)
{
    switch (code) {
      case Z3_SORT_ERROR: return eSortError;
      case Z3_PARSER_ERROR: return eParseError;
      default: return eError;
    }
}

static void
raise_message(Z3_error_code code, const char *msg)
{
    VALUE str = rb_str_new_cstr(msg && *msg ? msg : "Z3 error");
    VALUE exc = rb_exc_new_str(error_class_for(code), rb_funcall(str, rb_intern("strip"), 0));
    rb_ivar_set(exc, rb_intern("@code"), INT2NUM(code));
    rb_exc_raise(exc);
}

/*
 * Not every Z3 call resets the error code on entry (Z3 4.13's
 * Z3_parse_smtlib2_string doesn't), so an error left set would be reported
 * again by the next such call
 */
static void
clear_error(Z3_context ctx)
{
    Z3_set_error(ctx, Z3_OK);
}

/*
 * The message for the error just reported, copied with malloc, and the error
 * cleared. Taken before anything else runs: the next Z3 call or a GC (whose
 * frees call Z3) can replace it.
 */
static char *
take_error(zctx *z, Z3_error_code code)
{
    const char *msg = Z3_get_error_msg(z->ctx, code);
    char *copy = strdup(msg ? msg : "");
    clear_error(z->ctx);
    return copy;
}

/* Raises, freeing a message from take_error */
static void
raise_taken(Z3_error_code code, char *copy)
{
    VALUE str = rb_str_new_cstr(copy ? copy : "");
    free(copy);
    raise_message(code, StringValueCStr(str));
}

static void
raise_z3_error(zctx *z, Z3_error_code code)
{
    raise_taken(code, take_error(z, code));
}

#define ZCHECK(z) do { \
    Z3_error_code zcheck_e_ = Z3_get_error_code((z)->ctx); \
    if (zcheck_e_ != Z3_OK) raise_z3_error((z), zcheck_e_); \
} while (0)

/* Typed data */

static void
context_mark(void *p)
{
    context_data *c = p;
    if (c->z) rb_gc_mark(c->z->mutex);
}

static void
context_free(void *p)
{
    context_data *c = p;
    if (c->z) zctx_unref(c->z, 1);
    xfree(c);
}

static const rb_data_type_t context_type = {
    "Zzz::Context",
    { context_mark, context_free, NULL, },
    0, 0, RUBY_TYPED_FREE_IMMEDIATELY,
};

static void
zobj_mark(void *p)
{
    zobj *o = p;
    rb_gc_mark(o->context);
}

static void
zobj_free(void *p)
{
    zobj *o = p;
    if (o->z && o->ptr) release(o->z, o->kind, o->ptr);
    xfree(o);
}

#define ZOBJ_TYPE(var, name) \
    static const rb_data_type_t var = { \
        name, { zobj_mark, zobj_free, NULL, }, 0, 0, RUBY_TYPED_FREE_IMMEDIATELY, \
    }

ZOBJ_TYPE(expr_type, "Zzz::Expr");
ZOBJ_TYPE(sort_type, "Zzz::Sort");
ZOBJ_TYPE(decl_type, "Zzz::FuncDecl");
ZOBJ_TYPE(solver_type, "Zzz::Solver");
ZOBJ_TYPE(optimize_type, "Zzz::Optimize");
ZOBJ_TYPE(model_type, "Zzz::Model");

static zctx *
get_zctx(VALUE context)
{
    context_data *c = rb_check_typeddata(context, &context_type);
    if (!c->z) rb_raise(eError, "uninitialized context");
    return c->z;
}

static zobj *
get_zobj(VALUE v, const rb_data_type_t *type)
{
    zobj *o = rb_check_typeddata(v, type);
    if (!o->ptr) rb_raise(eError, "uninitialized %s", type->wrap_struct_name);
    return o;
}

#define EXPR(v) get_zobj((v), &expr_type)
#define SORT(v) get_zobj((v), &sort_type)
#define DECL(v) get_zobj((v), &decl_type)
#define AST(o) ((Z3_ast)(o)->ptr)

static void
same_context(zobj *a, zobj *b)
{
    if (a->z != b->z) rb_raise(eError, "objects belong to different contexts");
}

static VALUE
zobj_alloc(VALUE klass, const rb_data_type_t *type)
{
    zobj *o;
    return TypedData_Make_Struct(klass, zobj, type, o);
}

/* `ptr` must already hold its Z3 reference */
static VALUE
wrap(zctx *z, VALUE context, VALUE klass, const rb_data_type_t *type, zkind kind, void *ptr)
{
    zobj *o;
    VALUE obj = TypedData_Make_Struct(klass, zobj, type, o);
    o->z = z;
    RB_OBJ_WRITE(obj, &o->context, context);
    o->kind = kind;
    o->ptr = ptr;
    z->refs++;
    return obj;
}

static VALUE
expr_class(zctx *z, Z3_ast a)
{
    Z3_sort s = Z3_get_sort(z->ctx, a);
    switch (Z3_get_sort_kind(z->ctx, s)) {
      case Z3_BOOL_SORT: return cBoolExpr;
      case Z3_INT_SORT: return cIntExpr;
      case Z3_REAL_SORT: return cRealExpr;
      case Z3_BV_SORT: return cBitVecExpr;
      case Z3_ARRAY_SORT: return cArrayExpr;
      case Z3_DATATYPE_SORT: return cDatatypeExpr;
      case Z3_SEQ_SORT: return Z3_is_string_sort(z->ctx, s) ? cStringExpr : cSeqExpr;
      case Z3_RE_SORT: return cRegexExpr;
      default: return cExpr;
    }
}

/* Wrap the result of the Z3 call just made, raising its error if it failed */
static VALUE
wrap_expr(zctx *z, VALUE context, Z3_ast a)
{
    ZCHECK(z);
    if (!a) rb_raise(eError, "Z3 returned no expression");
    Z3_inc_ref(z->ctx, a);
    VALUE klass = expr_class(z, a);
    return wrap(z, context, klass, &expr_type, ZK_AST, a);
}

static VALUE
wrap_sort(zctx *z, VALUE context, Z3_sort s)
{
    ZCHECK(z);
    if (!s) rb_raise(eError, "Z3 returned no sort");
    Z3_inc_ref(z->ctx, Z3_sort_to_ast(z->ctx, s));
    VALUE klass = Z3_get_sort_kind(z->ctx, s) == Z3_DATATYPE_SORT ? cDatatypeSort : cSort;
    return wrap(z, context, klass, &sort_type, ZK_AST, Z3_sort_to_ast(z->ctx, s));
}

static VALUE
wrap_decl(zctx *z, VALUE context, Z3_func_decl d)
{
    ZCHECK(z);
    if (!d) rb_raise(eError, "Z3 returned no declaration");
    Z3_ast a = Z3_func_decl_to_ast(z->ctx, d);
    Z3_inc_ref(z->ctx, a);
    return wrap(z, context, cFuncDecl, &decl_type, ZK_AST, a);
}

/* Sorts and declarations are ASTs: Z3_sort_to_ast and Z3_func_decl_to_ast are casts */
#define SORT_PTR(o) ((Z3_sort)(o)->ptr)
#define DECL_PTR(o) ((Z3_func_decl)(o)->ptr)

/* Z3 returns strings in a buffer the next call reuses */
static VALUE
z3_string(zctx *z, Z3_string s)
{
    ZCHECK(z);
    return rb_utf8_str_new_cstr(s ? s : "");
}

static Z3_symbol
make_symbol(zctx *z, VALUE name)
{
    if (SYMBOL_P(name)) name = rb_sym2str(name);
    return Z3_mk_string_symbol(z->ctx, StringValueCStr(name));
}

static VALUE
symbol_to_s(zctx *z, Z3_symbol sym)
{
    if (Z3_get_symbol_kind(z->ctx, sym) == Z3_INT_SYMBOL) {
        return rb_sprintf("k!%d", Z3_get_symbol_int(z->ctx, sym));
    }
    return z3_string(z, Z3_get_symbol_string(z->ctx, sym));
}

/* Collect an Array of wrapped ASTs into a C array. The Array keeps them alive. */
static Z3_ast *
ast_array(VALUE ary, const rb_data_type_t *type, zctx *z, VALUE *buf, unsigned *n)
{
    Check_Type(ary, T_ARRAY);
    long len = RARRAY_LEN(ary);
    /* Always on the heap: ALLOCV would use this frame's stack for small arrays */
    Z3_ast *out = rb_alloc_tmp_buffer(buf, (len > 0 ? len : 1) * sizeof(Z3_ast));
    for (long i = 0; i < len; i++) {
        zobj *o = get_zobj(RARRAY_AREF(ary, i), type);
        if (o->z != z) rb_raise(eError, "objects belong to different contexts");
        out[i] = AST(o);
    }
    *n = (unsigned)len;
    return out;
}

static VALUE
ast_vector_to_a(zctx *z, VALUE context, Z3_ast_vector v)
{
    ZCHECK(z);
    Z3_ast_vector_inc_ref(z->ctx, v);
    unsigned n = Z3_ast_vector_size(z->ctx, v);
    /* Take references to every element before allocating anything */
    Z3_ast *elts = ALLOC_N(Z3_ast, n > 0 ? n : 1);
    for (unsigned i = 0; i < n; i++) {
        elts[i] = Z3_ast_vector_get(z->ctx, v, i);
        Z3_inc_ref(z->ctx, elts[i]);
    }
    Z3_ast_vector_dec_ref(z->ctx, v);
    VALUE ary = rb_ary_new_capa(n);
    for (unsigned i = 0; i < n; i++) {
        /* After this, the wrapper owns the reference taken above */
        VALUE klass = expr_class(z, elts[i]);
        rb_ary_push(ary, wrap(z, context, klass, &expr_type, ZK_AST, elts[i]));
        elts[i] = NULL;
    }
    xfree(elts);
    return ary;
}

/* Params */

typedef struct {
    zctx *z;
    VALUE pairs;
} params_build;

static int
params_collect_i(VALUE key, VALUE value, VALUE pairs)
{
    VALUE name = SYMBOL_P(key) ? rb_sym2str(key) : rb_String(key);
    if (!(value == Qtrue || value == Qfalse || RB_INTEGER_TYPE_P(value) ||
          RB_FLOAT_TYPE_P(value) || SYMBOL_P(value) || RB_TYPE_P(value, T_STRING))) {
        rb_raise(rb_eTypeError, "parameter %"PRIsVALUE" must be true, false, an Integer, a Float, a String or a Symbol, not %"PRIsVALUE,
                 name, rb_obj_class(value));
    }
    if (RB_INTEGER_TYPE_P(value)) {
        if (RTEST(rb_funcall(value, rb_intern("negative?"), 0)) || RTEST(rb_funcall(value, rb_intern(">"), 1, UINT2NUM(UINT_MAX)))) {
            rb_raise(rb_eRangeError, "parameter %"PRIsVALUE" must be between 0 and %u", name, UINT_MAX);
        }
    }
    if (SYMBOL_P(value)) value = rb_sym2str(value);
    rb_ary_push(pairs, rb_assoc_new(rb_str_new_frozen(name), value));
    return ST_CONTINUE;
}

/* Everything that can raise happens here, before any Z3 object exists */
static VALUE
params_collect(VALUE hash)
{
    VALUE pairs = rb_ary_new();
    if (NIL_P(hash)) return pairs;
    Check_Type(hash, T_HASH);
    rb_hash_foreach(hash, params_collect_i, pairs);
    return pairs;
}

/*
 * The user's parameters, checked against what the object accepts (Z3 itself
 * mostly ignores unknown ones), plus ctrl_c=false so that a SIGINT reaches Ruby
 * rather than a handler Z3 installs for the duration of the call. ctrl_c is
 * added after the check, as not every parameter set lists it.
 *
 * Raises if a parameter is unknown or has the wrong type.
 */
static Z3_params
params_build_z3(zctx *z, VALUE pairs, Z3_param_descrs descrs)
{
    /* First, before another call can free it */
    if (descrs) Z3_param_descrs_inc_ref(z->ctx, descrs);
    Z3_params p = Z3_mk_params(z->ctx);
    Z3_params_inc_ref(z->ctx, p);
    for (long i = 0; i < RARRAY_LEN(pairs); i++) {
        VALUE pair = RARRAY_AREF(pairs, i);
        Z3_symbol k = Z3_mk_string_symbol(z->ctx, RSTRING_PTR(RARRAY_AREF(pair, 0)));
        VALUE v = RARRAY_AREF(pair, 1);
        if (v == Qtrue || v == Qfalse) Z3_params_set_bool(z->ctx, p, k, v == Qtrue);
        else if (RB_INTEGER_TYPE_P(v)) Z3_params_set_uint(z->ctx, p, k, NUM2UINT(v));
        else if (RB_FLOAT_TYPE_P(v)) Z3_params_set_double(z->ctx, p, k, RFLOAT_VALUE(v));
        else Z3_params_set_symbol(z->ctx, p, k, Z3_mk_string_symbol(z->ctx, RSTRING_PTR(v)));
    }
    if (descrs) {
        Z3_params_validate(z->ctx, p, descrs);
        Z3_error_code e = Z3_get_error_code(z->ctx);
        /* dec_ref resets the error code, so keep the message by raising after */
        if (e != Z3_OK) {
            char *msg = take_error(z, e);
            Z3_param_descrs_dec_ref(z->ctx, descrs);
            Z3_params_dec_ref(z->ctx, p);
            raise_taken(e, msg);
        }
        Z3_param_descrs_dec_ref(z->ctx, descrs);
    }
    Z3_params_set_bool(z->ctx, p, Z3_mk_string_symbol(z->ctx, "ctrl_c"), false);
    return p;
}

/* Statistics */

static VALUE
stats_to_h(zctx *z, Z3_stats st)
{
    ZCHECK(z);
    Z3_stats_inc_ref(z->ctx, st);
    unsigned n = Z3_stats_size(z->ctx, st);
    VALUE keys = rb_ary_new_capa(n), vals = rb_ary_new_capa(n);
    /* Read everything first: allocation can run GC, and GC can call Z3 */
    char **names = ALLOC_N(char *, n > 0 ? n : 1);
    double *dv = ALLOC_N(double, n > 0 ? n : 1);
    unsigned *uv = ALLOC_N(unsigned, n > 0 ? n : 1);
    int *isu = ALLOC_N(int, n > 0 ? n : 1);
    for (unsigned i = 0; i < n; i++) {
        names[i] = strdup(Z3_stats_get_key(z->ctx, st, i));
        isu[i] = Z3_stats_is_uint(z->ctx, st, i);
        if (isu[i]) uv[i] = Z3_stats_get_uint_value(z->ctx, st, i);
        else dv[i] = Z3_stats_get_double_value(z->ctx, st, i);
    }
    Z3_stats_dec_ref(z->ctx, st);
    VALUE h = rb_hash_new();
    for (unsigned i = 0; i < n; i++) {
        rb_ary_push(keys, rb_str_new_cstr(names[i]));
        rb_ary_push(vals, isu[i] ? UINT2NUM(uv[i]) : DBL2NUM(dv[i]));
        free(names[i]);
    }
    xfree(names); xfree(dv); xfree(uv); xfree(isu);
    for (unsigned i = 0; i < n; i++) {
        rb_hash_aset(h, rb_funcall(RARRAY_AREF(keys, i), rb_intern("tr"), 2, rb_str_new_cstr(" "), rb_str_new_cstr("_")), RARRAY_AREF(vals, i));
    }
    return h;
}

/* Running without the GVL */

typedef struct {
    zctx *z;
    void *(*fn)(void *);
    void *arg;
} nogvl_call;

typedef struct {
    zctx *z;
    Z3_error_code err;
    char errmsg[4096];
} nogvl_result;

static void
nogvl_capture_error(nogvl_result *r)
{
    r->err = Z3_get_error_code(r->z->ctx);
    if (r->err != Z3_OK) {
        const char *m = Z3_get_error_msg(r->z->ctx, r->err);
        snprintf(r->errmsg, sizeof(r->errmsg), "%s", m ? m : "");
        clear_error(r->z->ctx);
    }
}

static void
ubf_interrupt(void *p)
{
    zctx *z = p;
    Z3_interrupt(z->ctx);
}

static VALUE
nogvl_body(VALUE p)
{
    nogvl_call *c = (nogvl_call *)p;
    rb_thread_call_without_gvl(c->fn, c->arg, ubf_interrupt, c->z);
    return Qnil;
}

static VALUE
nogvl_ensure(VALUE p)
{
    zctx *z = (zctx *)p;
    z->busy = 0;
    rb_mutex_unlock(z->mutex);
    flush_pending(z);
    return Qnil;
}

/*
 * Run fn(arg) with the GVL released. Interrupts pending before or arriving
 * during the call are raised after it, and the context is usable again by then.
 */
static void
run_nogvl(zctx *z, void *(*fn)(void *), nogvl_result *arg)
{
    zenter(z);
    if (rb_mutex_trylock(z->mutex) == Qfalse) rb_raise(eError, "context mutex unexpectedly held");
    z->busy = 1;
    nogvl_call c = { z, fn, arg };
    rb_ensure(nogvl_body, (VALUE)&c, nogvl_ensure, (VALUE)z);
    if (arg->err != Z3_OK) raise_message(arg->err, arg->errmsg);
}

static VALUE
lbool_to_sym(Z3_lbool r)
{
    switch (r) {
      case Z3_L_TRUE: return ID2SYM(rb_intern("sat"));
      case Z3_L_FALSE: return ID2SYM(rb_intern("unsat"));
      default: return ID2SYM(rb_intern("unknown"));
    }
}

/* Zzz::Context */

/* How many Z3 contexts exist, for finding leaks */
static VALUE
context_s_live_count(VALUE klass)
{
    return LONG2NUM(live_contexts);
}

static VALUE
context_alloc(VALUE klass)
{
    context_data *c;
    return TypedData_Make_Struct(klass, context_data, &context_type, c);
}

static int
config_collect_i(VALUE key, VALUE value, VALUE pairs)
{
    VALUE k = SYMBOL_P(key) ? rb_sym2str(key) : rb_String(key);
    VALUE v = (value == Qtrue || value == Qfalse) ? rb_obj_as_string(value) : rb_String(value);
    rb_ary_push(pairs, rb_assoc_new(rb_str_new_frozen(k), rb_str_new_frozen(v)));
    return ST_CONTINUE;
}

/*
 * call-seq: Zzz::Context.new(**config)
 *
 * Config is Z3's context parameters (+proof+, +unsat_core+, +model+, ...).
 * Most code never needs a context of its own: Zzz.context is the default one.
 */
static VALUE
context_initialize(int argc, VALUE *argv, VALUE self)
{
    context_data *c = rb_check_typeddata(self, &context_type);
    if (c->z) rb_raise(eError, "context already initialized");
    VALUE opts = Qnil;
    rb_scan_args(argc, argv, ":", &opts);
    VALUE pairs = rb_ary_new();
    if (!NIL_P(opts)) rb_hash_foreach(opts, config_collect_i, pairs);

    zctx *z = calloc(1, sizeof(zctx));
    if (!z) rb_memerror();
    z->mutex = rb_mutex_new();
    Z3_config cfg = Z3_mk_config();
    for (long i = 0; i < RARRAY_LEN(pairs); i++) {
        VALUE pair = RARRAY_AREF(pairs, i);
        Z3_set_param_value(cfg, RSTRING_PTR(RARRAY_AREF(pair, 0)), RSTRING_PTR(RARRAY_AREF(pair, 1)));
    }
    z->ctx = Z3_mk_context_rc(cfg);
    Z3_del_config(cfg);
    if (!z->ctx) {
        free(z);
        rb_raise(eError, "could not create a Z3 context");
    }
    Z3_set_error_handler(z->ctx, NULL);
    rb_gc_adjust_memory_usage(CONTEXT_MEMORY);
    live_contexts++;
    z->refs = 1;
    c->z = z;
    RB_OBJ_WRITTEN(self, Qundef, z->mutex);
    return self;
}

/*
 * Stops whatever this context is running in another thread: the running
 * check returns :unknown. Safe to call from any thread.
 */
static VALUE
context_interrupt(VALUE self)
{
    zctx *z = get_zctx(self);
    Z3_interrupt(z->ctx);
    return Qnil;
}

#define CTX_SORT(name, call) \
    static VALUE context_##name(VALUE self) { \
        zctx *z = get_zctx(self); zenter(z); \
        return wrap_sort(z, self, call(z->ctx)); \
    }
CTX_SORT(bool_sort, Z3_mk_bool_sort)
CTX_SORT(int_sort, Z3_mk_int_sort)
CTX_SORT(real_sort, Z3_mk_real_sort)
CTX_SORT(string_sort, Z3_mk_string_sort)

static VALUE
context_bitvec_sort(VALUE self, VALUE size)
{
    zctx *z = get_zctx(self);
    unsigned n = NUM2UINT(size);
    zenter(z);
    return wrap_sort(z, self, Z3_mk_bv_sort(z->ctx, n));
}

static VALUE
context_array_sort(VALUE self, VALUE domain, VALUE range)
{
    zctx *z = get_zctx(self);
    zobj *d = SORT(domain), *r = SORT(range);
    if (d->z != z || r->z != z) rb_raise(eError, "objects belong to different contexts");
    zenter(z);
    VALUE res = wrap_sort(z, self, Z3_mk_array_sort(z->ctx, SORT_PTR(d), SORT_PTR(r)));
    RB_GC_GUARD(domain); RB_GC_GUARD(range);
    return res;
}

static VALUE
context_seq_sort(VALUE self, VALUE elem)
{
    zctx *z = get_zctx(self);
    zobj *e = SORT(elem);
    if (e->z != z) rb_raise(eError, "objects belong to different contexts");
    zenter(z);
    VALUE res = wrap_sort(z, self, Z3_mk_seq_sort(z->ctx, SORT_PTR(e)));
    RB_GC_GUARD(elem);
    return res;
}

static VALUE
context_uninterpreted_sort(VALUE self, VALUE name)
{
    zctx *z = get_zctx(self);
    zenter(z);
    return wrap_sort(z, self, Z3_mk_uninterpreted_sort(z->ctx, make_symbol(z, name)));
}

static VALUE
context_enum_sort(VALUE self, VALUE name, VALUE names)
{
    zctx *z = get_zctx(self);
    Check_Type(names, T_ARRAY);
    long n = RARRAY_LEN(names);
    if (n == 0) rb_raise(rb_eArgError, "an enumeration needs at least one value");
    VALUE strs = rb_ary_new_capa(n);
    for (long i = 0; i < n; i++) {
        VALUE v = RARRAY_AREF(names, i);
        VALUE str = rb_str_new_frozen(SYMBOL_P(v) ? rb_sym2str(v) : StringValue(v));
        StringValueCStr(str); /* raises on NUL here rather than halfway through */
        rb_ary_push(strs, str);
    }
    VALUE nm = SYMBOL_P(name) ? rb_sym2str(name) : StringValue(name);
    StringValueCStr(nm);
    VALUE buf1, buf2, buf3;
    Z3_symbol *syms = ALLOCV_N(Z3_symbol, buf1, n);
    Z3_func_decl *consts = ALLOCV_N(Z3_func_decl, buf2, n);
    Z3_func_decl *testers = ALLOCV_N(Z3_func_decl, buf3, n);
    zenter(z);
    for (long i = 0; i < n; i++) syms[i] = Z3_mk_string_symbol(z->ctx, RSTRING_PTR(RARRAY_AREF(strs, i)));
    /* The out arrays are required; the declarations are read off the sort later */
    Z3_sort s = Z3_mk_enumeration_sort(z->ctx, Z3_mk_string_symbol(z->ctx, RSTRING_PTR(nm)),
                                       (unsigned)n, syms, consts, testers);
    VALUE res = wrap_sort(z, self, s);
    ALLOCV_END(buf1); ALLOCV_END(buf2); ALLOCV_END(buf3);
    return res;
}

/*
 * call-seq: _datatypes(names, specs) -> [Sort, ...]
 *
 * Declares datatypes together, so they can refer to each other. +specs+ has
 * one entry per name: its constructors, each [name, recognizer_name, fields],
 * each field [name, sort] where sort is a Sort, or an Integer indexing +names+
 * for a datatype being declared here. Ruby has checked the shape already.
 */
static VALUE
context_datatypes(VALUE self, VALUE names, VALUE specs)
{
    zctx *z = get_zctx(self);
    Check_Type(names, T_ARRAY);
    Check_Type(specs, T_ARRAY);
    long nsorts = RARRAY_LEN(names);
    if (nsorts == 0 || RARRAY_LEN(specs) != nsorts) rb_raise(rb_eArgError, "one spec per datatype name");

    /* Everything that can raise, before any Z3 object exists */
    long nctors = 0, nfields = 0;
    for (long i = 0; i < nsorts; i++) {
        VALUE nm = RARRAY_AREF(names, i);
        StringValueCStr(nm);
        VALUE ctors = RARRAY_AREF(specs, i);
        Check_Type(ctors, T_ARRAY);
        if (RARRAY_LEN(ctors) == 0) rb_raise(rb_eArgError, "a datatype needs at least one constructor");
        for (long j = 0; j < RARRAY_LEN(ctors); j++) {
            VALUE c = RARRAY_AREF(ctors, j);
            Check_Type(c, T_ARRAY);
            if (RARRAY_LEN(c) != 3) rb_raise(rb_eArgError, "constructor spec is [name, recognizer, fields]");
            VALUE cname = RARRAY_AREF(c, 0), rname = RARRAY_AREF(c, 1);
            StringValueCStr(cname);
            StringValueCStr(rname);
            VALUE fields = RARRAY_AREF(c, 2);
            Check_Type(fields, T_ARRAY);
            for (long k = 0; k < RARRAY_LEN(fields); k++) {
                VALUE f = RARRAY_AREF(fields, k);
                Check_Type(f, T_ARRAY);
                if (RARRAY_LEN(f) != 2) rb_raise(rb_eArgError, "field spec is [name, sort]");
                VALUE fname = RARRAY_AREF(f, 0);
                StringValueCStr(fname);
                VALUE fs = RARRAY_AREF(f, 1);
                if (RB_INTEGER_TYPE_P(fs)) {
                    long ref = NUM2LONG(fs);
                    if (ref < 0 || ref >= nsorts) rb_raise(rb_eArgError, "datatype reference %ld out of range", ref);
                } else if (SORT(fs)->z != z) {
                    rb_raise(eError, "objects belong to different contexts");
                }
                nfields++;
            }
            nctors++;
        }
    }

    VALUE b1, b2, b3, b4, b5, b6, b7;
    Z3_symbol *sort_names = ALLOCV_N(Z3_symbol, b1, nsorts);
    Z3_sort *sorts = ALLOCV_N(Z3_sort, b2, nsorts);
    Z3_constructor_list *lists = ALLOCV_N(Z3_constructor_list, b3, nsorts);
    Z3_constructor *ctors = ALLOCV_N(Z3_constructor, b4, nctors);
    Z3_symbol *field_names = ALLOCV_N(Z3_symbol, b5, nfields > 0 ? nfields : 1);
    Z3_sort *field_sorts = ALLOCV_N(Z3_sort, b6, nfields > 0 ? nfields : 1);
    unsigned *field_refs = ALLOCV_N(unsigned, b7, nfields > 0 ? nfields : 1);

    zenter(z);
    long ci = 0;
    for (long i = 0; i < nsorts; i++) {
        sort_names[i] = Z3_mk_string_symbol(z->ctx, RSTRING_PTR(RARRAY_AREF(names, i)));
        VALUE cs = RARRAY_AREF(specs, i);
        long first = ci;
        for (long j = 0; j < RARRAY_LEN(cs); j++, ci++) {
            VALUE c = RARRAY_AREF(cs, j);
            VALUE fields = RARRAY_AREF(c, 2);
            unsigned nf = (unsigned)RARRAY_LEN(fields);
            for (unsigned k = 0; k < nf; k++) {
                VALUE f = RARRAY_AREF(fields, k);
                VALUE fs = RARRAY_AREF(f, 1);
                field_names[k] = Z3_mk_string_symbol(z->ctx, RSTRING_PTR(RARRAY_AREF(f, 0)));
                if (RB_INTEGER_TYPE_P(fs)) {
                    field_sorts[k] = NULL;
                    field_refs[k] = (unsigned)NUM2LONG(fs);
                } else {
                    field_sorts[k] = SORT_PTR(SORT(fs));
                    field_refs[k] = 0;
                }
            }
            ctors[ci] = Z3_mk_constructor(z->ctx,
                                          Z3_mk_string_symbol(z->ctx, RSTRING_PTR(RARRAY_AREF(c, 0))),
                                          Z3_mk_string_symbol(z->ctx, RSTRING_PTR(RARRAY_AREF(c, 1))),
                                          nf, field_names, field_sorts, field_refs);
        }
        lists[i] = Z3_mk_constructor_list(z->ctx, (unsigned)(ci - first), ctors + first);
    }
    Z3_mk_datatypes(z->ctx, (unsigned)nsorts, sort_names, sorts, lists);
    Z3_error_code e = Z3_get_error_code(z->ctx);
    char *msg = NULL;
    if (e == Z3_OK) {
        /* Before the frees below, which are Z3 calls too */
        for (long i = 0; i < nsorts; i++) Z3_inc_ref(z->ctx, Z3_sort_to_ast(z->ctx, sorts[i]));
    } else {
        msg = take_error(z, e);
    }
    for (long i = 0; i < nsorts; i++) Z3_del_constructor_list(z->ctx, lists[i]);
    for (long i = 0; i < nctors; i++) Z3_del_constructor(z->ctx, ctors[i]);
    if (msg) raise_taken(e, msg);

    /* Each wrapper takes over a reference taken above */
    VALUE result = rb_ary_new_capa(nsorts);
    for (long i = 0; i < nsorts; i++) {
        rb_ary_push(result, wrap(z, self, cDatatypeSort, &sort_type, ZK_AST, sorts[i]));
    }
    ALLOCV_END(b1); ALLOCV_END(b2); ALLOCV_END(b3); ALLOCV_END(b4);
    ALLOCV_END(b5); ALLOCV_END(b6); ALLOCV_END(b7);
    RB_GC_GUARD(names); RB_GC_GUARD(specs);
    return result;
}

static VALUE
context_const(VALUE self, VALUE name, VALUE sort)
{
    zctx *z = get_zctx(self);
    zobj *s = SORT(sort);
    if (s->z != z) rb_raise(eError, "objects belong to different contexts");
    zenter(z);
    VALUE res = wrap_expr(z, self, Z3_mk_const(z->ctx, make_symbol(z, name), SORT_PTR(s)));
    RB_GC_GUARD(sort);
    return res;
}

static VALUE
context_fresh_const(VALUE self, VALUE prefix, VALUE sort)
{
    zctx *z = get_zctx(self);
    zobj *s = SORT(sort);
    if (s->z != z) rb_raise(eError, "objects belong to different contexts");
    zenter(z);
    VALUE res = wrap_expr(z, self, Z3_mk_fresh_const(z->ctx, StringValueCStr(prefix), SORT_PTR(s)));
    RB_GC_GUARD(sort);
    return res;
}

static VALUE
context_numeral(VALUE self, VALUE str, VALUE sort)
{
    zctx *z = get_zctx(self);
    zobj *s = SORT(sort);
    if (s->z != z) rb_raise(eError, "objects belong to different contexts");
    const char *cs = StringValueCStr(str);
    zenter(z);
    VALUE res = wrap_expr(z, self, Z3_mk_numeral(z->ctx, cs, SORT_PTR(s)));
    RB_GC_GUARD(sort); RB_GC_GUARD(str);
    return res;
}

static VALUE
context_bool_val(VALUE self, VALUE b)
{
    zctx *z = get_zctx(self);
    zenter(z);
    return wrap_expr(z, self, RTEST(b) ? Z3_mk_true(z->ctx) : Z3_mk_false(z->ctx));
}

static VALUE
context_string_val(VALUE self, VALUE str)
{
    zctx *z = get_zctx(self);
    VALUE cps = rb_funcall(rb_str_encode(StringValue(str), rb_str_new_cstr("UTF-8"), 0, Qnil), rb_intern("codepoints"), 0);
    long n = RARRAY_LEN(cps);
    VALUE buf;
    unsigned *chars = ALLOCV_N(unsigned, buf, n > 0 ? n : 1);
    for (long i = 0; i < n; i++) chars[i] = NUM2UINT(RARRAY_AREF(cps, i));
    zenter(z);
    VALUE res = wrap_expr(z, self, Z3_mk_u32string(z->ctx, (unsigned)n, chars));
    ALLOCV_END(buf);
    return res;
}

static VALUE
context_func_decl(VALUE self, VALUE name, VALUE domain, VALUE range)
{
    zctx *z = get_zctx(self);
    zobj *r = SORT(range);
    if (r->z != z) rb_raise(eError, "objects belong to different contexts");
    VALUE buf;
    unsigned n;
    Z3_ast *d = ast_array(domain, &sort_type, z, &buf, &n);
    zenter(z);
    Z3_sort *ds = (Z3_sort *)d;
    for (unsigned i = 0; i < n; i++) ds[i] = (Z3_sort)d[i];
    VALUE res = wrap_decl(z, self, Z3_mk_func_decl(z->ctx, make_symbol(z, name), n, ds, SORT_PTR(r)));
    ALLOCV_END(buf);
    RB_GC_GUARD(domain); RB_GC_GUARD(range);
    return res;
}

static VALUE
context_parse_smt2(VALUE self, VALUE str)
{
    zctx *z = get_zctx(self);
    const char *s = StringValueCStr(str);
    zenter(z);
    Z3_ast_vector v = Z3_parse_smtlib2_string(z->ctx, s, 0, NULL, NULL, 0, NULL, NULL);
    VALUE res = ast_vector_to_a(z, self, v);
    RB_GC_GUARD(str);
    return res;
}

static VALUE
context_solver(VALUE self, VALUE logic, VALUE params)
{
    zctx *z = get_zctx(self);
    VALUE pairs = params_collect(params);
    zenter(z);
    Z3_solver s = NIL_P(logic) ? Z3_mk_solver(z->ctx)
                               : Z3_mk_solver_for_logic(z->ctx, make_symbol(z, logic));
    ZCHECK(z);
    Z3_solver_inc_ref(z->ctx, s);
    VALUE obj = wrap(z, self, cSolver, &solver_type, ZK_SOLVER, s);
    Z3_params p = params_build_z3(z, pairs, Z3_solver_get_param_descrs(z->ctx, s));
    Z3_solver_set_params(z->ctx, s, p);
    Z3_error_code e = Z3_get_error_code(z->ctx);
    char *msg = e != Z3_OK ? take_error(z, e) : NULL;
    Z3_params_dec_ref(z->ctx, p);
    if (msg) raise_taken(e, msg);
    return obj;
}

static VALUE
context_optimize(VALUE self, VALUE params)
{
    zctx *z = get_zctx(self);
    VALUE pairs = params_collect(params);
    zenter(z);
    Z3_optimize o = Z3_mk_optimize(z->ctx);
    ZCHECK(z);
    Z3_optimize_inc_ref(z->ctx, o);
    VALUE obj = wrap(z, self, cOptimize, &optimize_type, ZK_OPTIMIZE, o);
    Z3_params p = params_build_z3(z, pairs, Z3_optimize_get_param_descrs(z->ctx, o));
    Z3_optimize_set_params(z->ctx, o, p);
    Z3_error_code e = Z3_get_error_code(z->ctx);
    char *msg = e != Z3_OK ? take_error(z, e) : NULL;
    Z3_params_dec_ref(z->ctx, p);
    if (msg) raise_taken(e, msg);
    return obj;
}

/* Zzz::Native: one function per Z3 constructor, taking and returning Exprs */

#define DEF_UN(fn) \
    static VALUE n_##fn(VALUE m, VALUE a) { \
        zobj *A = EXPR(a); zenter(A->z); \
        VALUE r = wrap_expr(A->z, A->context, Z3_##fn(A->z->ctx, AST(A))); \
        RB_GC_GUARD(a); return r; \
    }
#define DEF_BIN(fn) \
    static VALUE n_##fn(VALUE m, VALUE a, VALUE b) { \
        zobj *A = EXPR(a), *B = EXPR(b); same_context(A, B); zenter(A->z); \
        VALUE r = wrap_expr(A->z, A->context, Z3_##fn(A->z->ctx, AST(A), AST(B))); \
        RB_GC_GUARD(a); RB_GC_GUARD(b); return r; \
    }
#define DEF_TERN(fn) \
    static VALUE n_##fn(VALUE m, VALUE a, VALUE b, VALUE c) { \
        zobj *A = EXPR(a), *B = EXPR(b), *C = EXPR(c); \
        same_context(A, B); same_context(A, C); zenter(A->z); \
        VALUE r = wrap_expr(A->z, A->context, Z3_##fn(A->z->ctx, AST(A), AST(B), AST(C))); \
        RB_GC_GUARD(a); RB_GC_GUARD(b); RB_GC_GUARD(c); return r; \
    }
#define DEF_NARY(fn) \
    static VALUE n_##fn(VALUE m, VALUE ary) { \
        Check_Type(ary, T_ARRAY); \
        if (RARRAY_LEN(ary) == 0) rb_raise(rb_eArgError, #fn " needs at least one argument"); \
        zobj *A = EXPR(RARRAY_AREF(ary, 0)); \
        VALUE buf; unsigned n; \
        Z3_ast *args = ast_array(ary, &expr_type, A->z, &buf, &n); \
        zenter(A->z); \
        VALUE r = wrap_expr(A->z, A->context, Z3_##fn(A->z->ctx, n, args)); \
        ALLOCV_END(buf); RB_GC_GUARD(ary); return r; \
    }

#define UNOPS(X) X(mk_not) X(mk_unary_minus) X(mk_int2real) X(mk_real2int) X(mk_is_int) \
    X(mk_bvnot) X(mk_bvneg) X(mk_bvredand) X(mk_bvredor) X(mk_seq_length) \
    X(mk_str_to_int) X(mk_int_to_str) \
    X(mk_seq_to_re) X(mk_re_star) X(mk_re_plus) X(mk_re_option) X(mk_re_complement)
#define BINOPS(X) X(mk_eq) X(mk_lt) X(mk_le) X(mk_gt) X(mk_ge) X(mk_div) X(mk_mod) \
    X(mk_rem) X(mk_power) X(mk_implies) X(mk_xor) X(mk_iff) \
    X(mk_bvand) X(mk_bvor) X(mk_bvxor) X(mk_bvadd) X(mk_bvsub) X(mk_bvmul) \
    X(mk_bvudiv) X(mk_bvsdiv) X(mk_bvurem) X(mk_bvsrem) X(mk_bvsmod) \
    X(mk_bvult) X(mk_bvslt) X(mk_bvule) X(mk_bvsle) X(mk_bvugt) X(mk_bvsgt) \
    X(mk_bvuge) X(mk_bvsge) X(mk_bvshl) X(mk_bvlshr) X(mk_bvashr) \
    X(mk_ext_rotate_left) X(mk_ext_rotate_right) X(mk_concat) X(mk_select) \
    X(mk_seq_contains) X(mk_seq_prefix) X(mk_seq_suffix) X(mk_seq_at) \
    X(mk_str_lt) X(mk_str_le) \
    X(mk_re_range) X(mk_seq_in_re) X(mk_re_diff)
#define TERNOPS(X) X(mk_ite) X(mk_store) X(mk_seq_extract) X(mk_seq_index) X(mk_seq_replace)
#define NARYOPS(X) X(mk_and) X(mk_or) X(mk_add) X(mk_mul) X(mk_sub) X(mk_distinct) X(mk_seq_concat) \
    X(mk_re_concat) X(mk_re_union) X(mk_re_intersect)

UNOPS(DEF_UN)
BINOPS(DEF_BIN)
TERNOPS(DEF_TERN)
NARYOPS(DEF_NARY)

#define DEF_UINT_UN(fn) \
    static VALUE n_##fn(VALUE m, VALUE i, VALUE a) { \
        unsigned u = NUM2UINT(i); zobj *A = EXPR(a); zenter(A->z); \
        VALUE r = wrap_expr(A->z, A->context, Z3_##fn(A->z->ctx, u, AST(A))); \
        RB_GC_GUARD(a); return r; \
    }
DEF_UINT_UN(mk_zero_ext)
DEF_UINT_UN(mk_sign_ext)
DEF_UINT_UN(mk_int2bv)
DEF_UINT_UN(mk_rotate_left)
DEF_UINT_UN(mk_rotate_right)

static VALUE
n_mk_extract(VALUE m, VALUE hi, VALUE lo, VALUE a)
{
    unsigned h = NUM2UINT(hi), l = NUM2UINT(lo);
    zobj *A = EXPR(a);
    zenter(A->z);
    VALUE r = wrap_expr(A->z, A->context, Z3_mk_extract(A->z->ctx, h, l, AST(A)));
    RB_GC_GUARD(a);
    return r;
}

/* Z3 reads hi == 0 as unbounded; Ruby says that with nil before getting here */
static VALUE
n_mk_re_loop(VALUE m, VALUE a, VALUE lo, VALUE hi)
{
    unsigned l = NUM2UINT(lo), h = NUM2UINT(hi);
    zobj *A = EXPR(a);
    zenter(A->z);
    VALUE r = wrap_expr(A->z, A->context, Z3_mk_re_loop(A->z->ctx, AST(A), l, h));
    RB_GC_GUARD(a);
    return r;
}

static VALUE
n_mk_re_power(VALUE m, VALUE a, VALUE n)
{
    unsigned k = NUM2UINT(n);
    zobj *A = EXPR(a);
    zenter(A->z);
    VALUE r = wrap_expr(A->z, A->context, Z3_mk_re_power(A->z->ctx, AST(A), k));
    RB_GC_GUARD(a);
    return r;
}

/* Regexes over a sequence sort: the empty language, every string, any one element */
#define DEF_RE_CONST(fn) \
    static VALUE n_##fn(VALUE m, VALUE seq_sort) { \
        zobj *S = SORT(seq_sort); zenter(S->z); \
        Z3_sort re = Z3_mk_re_sort(S->z->ctx, SORT_PTR(S)); \
        ZCHECK(S->z); \
        VALUE r = wrap_expr(S->z, S->context, Z3_##fn(S->z->ctx, re)); \
        RB_GC_GUARD(seq_sort); return r; \
    }
DEF_RE_CONST(mk_re_empty)
DEF_RE_CONST(mk_re_full)
DEF_RE_CONST(mk_re_allchar)

/* At most / at least k of the Bools hold */
static VALUE
cardinality(VALUE ary, VALUE k, int at_most)
{
    Check_Type(ary, T_ARRAY);
    if (RARRAY_LEN(ary) == 0) rb_raise(rb_eArgError, "needs at least one Bool");
    unsigned kk = NUM2UINT(k);
    zobj *A = EXPR(RARRAY_AREF(ary, 0));
    VALUE buf;
    unsigned n;
    Z3_ast *args = ast_array(ary, &expr_type, A->z, &buf, &n);
    zenter(A->z);
    Z3_ast r = at_most ? Z3_mk_atmost(A->z->ctx, n, args, kk) : Z3_mk_atleast(A->z->ctx, n, args, kk);
    VALUE res = wrap_expr(A->z, A->context, r);
    ALLOCV_END(buf);
    RB_GC_GUARD(ary);
    return res;
}

static VALUE n_mk_atmost(VALUE m, VALUE ary, VALUE k) { return cardinality(ary, k, 1); }
static VALUE n_mk_atleast(VALUE m, VALUE ary, VALUE k) { return cardinality(ary, k, 0); }

/* sum of coeffs[i] for each args[i] that holds, compared with k */
static VALUE
pseudo_boolean(VALUE ary, VALUE coeffs, VALUE k, int which)
{
    Check_Type(ary, T_ARRAY);
    Check_Type(coeffs, T_ARRAY);
    long len = RARRAY_LEN(ary);
    if (len == 0) rb_raise(rb_eArgError, "needs at least one Bool");
    if (RARRAY_LEN(coeffs) != len) rb_raise(rb_eArgError, "needs one coefficient per Bool");
    int kk = NUM2INT(k);
    VALUE cbuf;
    int *cs = ALLOCV_N(int, cbuf, len);
    for (long i = 0; i < len; i++) cs[i] = NUM2INT(RARRAY_AREF(coeffs, i));
    zobj *A = EXPR(RARRAY_AREF(ary, 0));
    VALUE buf;
    unsigned n;
    Z3_ast *args = ast_array(ary, &expr_type, A->z, &buf, &n);
    zenter(A->z);
    Z3_ast r;
    switch (which) {
      case 0: r = Z3_mk_pble(A->z->ctx, n, args, cs, kk); break;
      case 1: r = Z3_mk_pbge(A->z->ctx, n, args, cs, kk); break;
      default: r = Z3_mk_pbeq(A->z->ctx, n, args, cs, kk); break;
    }
    VALUE res = wrap_expr(A->z, A->context, r);
    ALLOCV_END(buf);
    ALLOCV_END(cbuf);
    RB_GC_GUARD(ary);
    return res;
}

static VALUE n_mk_pble(VALUE m, VALUE a, VALUE c, VALUE k) { return pseudo_boolean(a, c, k, 0); }
static VALUE n_mk_pbge(VALUE m, VALUE a, VALUE c, VALUE k) { return pseudo_boolean(a, c, k, 1); }
static VALUE n_mk_pbeq(VALUE m, VALUE a, VALUE c, VALUE k) { return pseudo_boolean(a, c, k, 2); }

static VALUE
n_mk_bv2int(VALUE m, VALUE a, VALUE is_signed)
{
    zobj *A = EXPR(a);
    zenter(A->z);
    VALUE r = wrap_expr(A->z, A->context, Z3_mk_bv2int(A->z->ctx, AST(A), RTEST(is_signed)));
    RB_GC_GUARD(a);
    return r;
}

static VALUE
n_mk_const_array(VALUE m, VALUE sort, VALUE v)
{
    zobj *S = SORT(sort), *V = EXPR(v);
    same_context(S, V);
    zenter(S->z);
    VALUE r = wrap_expr(S->z, S->context, Z3_mk_const_array(S->z->ctx, SORT_PTR(S), AST(V)));
    RB_GC_GUARD(sort); RB_GC_GUARD(v);
    return r;
}

static VALUE
n_mk_app(VALUE m, VALUE decl, VALUE args)
{
    zobj *D = DECL(decl);
    VALUE buf;
    unsigned n;
    Z3_ast *a = ast_array(args, &expr_type, D->z, &buf, &n);
    zenter(D->z);
    VALUE r = wrap_expr(D->z, D->context, Z3_mk_app(D->z->ctx, DECL_PTR(D), n, a));
    ALLOCV_END(buf);
    RB_GC_GUARD(decl); RB_GC_GUARD(args);
    return r;
}

static VALUE
quantifier(VALUE bound, VALUE body, int is_forall)
{
    zobj *B = EXPR(body);
    VALUE buf;
    unsigned n;
    Z3_ast *vars = ast_array(bound, &expr_type, B->z, &buf, &n);
    if (n == 0) rb_raise(rb_eArgError, "a quantifier needs at least one variable");
    zenter(B->z);
    Z3_app *apps = (Z3_app *)vars;
    for (unsigned i = 0; i < n; i++) {
        if (!Z3_is_app(B->z->ctx, vars[i]) || Z3_get_arity(B->z->ctx, Z3_get_app_decl(B->z->ctx, Z3_to_app(B->z->ctx, vars[i]))) != 0) {
            rb_raise(rb_eArgError, "quantified variables must be constants");
        }
        apps[i] = Z3_to_app(B->z->ctx, vars[i]);
    }
    Z3_ast q = is_forall ? Z3_mk_forall_const(B->z->ctx, 0, n, apps, 0, NULL, AST(B))
                         : Z3_mk_exists_const(B->z->ctx, 0, n, apps, 0, NULL, AST(B));
    VALUE r = wrap_expr(B->z, B->context, q);
    ALLOCV_END(buf);
    RB_GC_GUARD(bound); RB_GC_GUARD(body);
    return r;
}

static VALUE n_mk_forall_const(VALUE m, VALUE bound, VALUE body) { return quantifier(bound, body, 1); }
static VALUE n_mk_exists_const(VALUE m, VALUE bound, VALUE body) { return quantifier(bound, body, 0); }

static VALUE
n_substitute(VALUE m, VALUE a, VALUE from, VALUE to)
{
    zobj *A = EXPR(a);
    VALUE buf1, buf2;
    unsigned n1, n2;
    Z3_ast *f = ast_array(from, &expr_type, A->z, &buf1, &n1);
    Z3_ast *t = ast_array(to, &expr_type, A->z, &buf2, &n2);
    if (n1 != n2) rb_raise(rb_eArgError, "substitute needs as many replacements as targets");
    zenter(A->z);
    VALUE r = wrap_expr(A->z, A->context, Z3_substitute(A->z->ctx, AST(A), n1, f, t));
    ALLOCV_END(buf1); ALLOCV_END(buf2);
    RB_GC_GUARD(a); RB_GC_GUARD(from); RB_GC_GUARD(to);
    return r;
}

typedef struct {
    nogvl_result r;
    Z3_ast in;
    Z3_params params;
    Z3_ast out;
} simplify_args;

static void *
simplify_nogvl(void *p)
{
    simplify_args *a = p;
    a->out = Z3_simplify_ex(a->r.z->ctx, a->in, a->params);
    nogvl_capture_error(&a->r);
    /* Take the reference here: nothing else may touch the context between the
     * call and this, and once the GVL is back GC may run */
    if (a->r.err == Z3_OK && a->out) Z3_inc_ref(a->r.z->ctx, a->out);
    return NULL;
}

static VALUE
simplify_dec_params(VALUE p)
{
    simplify_args *a = (simplify_args *)p;
    Z3_params_dec_ref(a->r.z->ctx, a->params);
    return Qnil;
}

static VALUE
simplify_run(VALUE p)
{
    simplify_args *a = (simplify_args *)p;
    run_nogvl(a->r.z, simplify_nogvl, &a->r);
    return Qnil;
}

static VALUE
n_simplify(VALUE m, VALUE a, VALUE params)
{
    zobj *A = EXPR(a);
    zctx *z = A->z;
    VALUE pairs = params_collect(params);
    zenter(z);
    simplify_args args;
    memset(&args, 0, sizeof(args));
    args.r.z = z;
    args.in = AST(A);
    args.params = params_build_z3(z, pairs, Z3_simplify_get_param_descrs(z->ctx));
    rb_ensure(simplify_run, (VALUE)&args, simplify_dec_params, (VALUE)&args);
    VALUE klass = expr_class(z, args.out);
    VALUE r = wrap(z, A->context, klass, &expr_type, ZK_AST, args.out);
    RB_GC_GUARD(a);
    return r;
}

/* Zzz::Expr */

static VALUE
expr_to_s(VALUE self)
{
    zobj *A = EXPR(self);
    zenter(A->z);
    return z3_string(A->z, Z3_ast_to_string(A->z->ctx, AST(A)));
}

static VALUE
expr_sort(VALUE self)
{
    zobj *A = EXPR(self);
    zenter(A->z);
    return wrap_sort(A->z, A->context, Z3_get_sort(A->z->ctx, AST(A)));
}

static VALUE
ast_hash(VALUE self)
{
    zobj *A = rb_check_typeddata(self, RTYPEDDATA_TYPE(self));
    if (!A->ptr) return INT2FIX(0);
    zenter(A->z);
    return UINT2NUM(Z3_get_ast_hash(A->z->ctx, AST(A)));
}

static VALUE
ast_eql(VALUE self, VALUE other)
{
    if (!RB_TYPE_P(other, T_DATA) || !RTYPEDDATA_P(other) || RTYPEDDATA_TYPE(other) != RTYPEDDATA_TYPE(self)) return Qfalse;
    zobj *A = rb_check_typeddata(self, RTYPEDDATA_TYPE(self));
    zobj *B = rb_check_typeddata(other, RTYPEDDATA_TYPE(self));
    if (!A->ptr || !B->ptr || A->z != B->z) return Qfalse;
    zenter(A->z);
    return Z3_is_eq_ast(A->z->ctx, AST(A), AST(B)) ? Qtrue : Qfalse;
}

static VALUE
ast_context(VALUE self)
{
    zobj *A = rb_check_typeddata(self, RTYPEDDATA_TYPE(self));
    return A->context;
}

static VALUE
expr_ast_kind(VALUE self)
{
    zobj *A = EXPR(self);
    zenter(A->z);
    switch (Z3_get_ast_kind(A->z->ctx, AST(A))) {
      case Z3_NUMERAL_AST: return ID2SYM(rb_intern("numeral"));
      case Z3_APP_AST: return ID2SYM(rb_intern("app"));
      case Z3_VAR_AST: return ID2SYM(rb_intern("var"));
      case Z3_QUANTIFIER_AST: return ID2SYM(rb_intern("quantifier"));
      default: return ID2SYM(rb_intern("unknown"));
    }
}

static VALUE
expr_numeral_p(VALUE self)
{
    zobj *A = EXPR(self);
    zenter(A->z);
    return Z3_is_numeral_ast(A->z->ctx, AST(A)) ? Qtrue : Qfalse;
}

static VALUE
expr_algebraic_p(VALUE self)
{
    zobj *A = EXPR(self);
    zenter(A->z);
    return Z3_is_algebraic_number(A->z->ctx, AST(A)) ? Qtrue : Qfalse;
}

/* Integer and bit-vector numerals, as a String Ruby can parse */
static VALUE
expr_numeral_string(VALUE self)
{
    zobj *A = EXPR(self);
    zenter(A->z);
    if (!Z3_is_numeral_ast(A->z->ctx, AST(A))) return Qnil;
    return z3_string(A->z, Z3_get_numeral_string(A->z->ctx, AST(A)));
}

/* A rational numeral as [numerator, denominator] Strings */
static VALUE
expr_rational_parts(VALUE self)
{
    zobj *A = EXPR(self);
    zctx *z = A->z;
    zenter(z);
    if (!Z3_is_numeral_ast(z->ctx, AST(A))) return Qnil;
    Z3_ast num = Z3_get_numerator(z->ctx, AST(A));
    ZCHECK(z);
    Z3_inc_ref(z->ctx, num);
    char *ns = strdup(Z3_get_numeral_string(z->ctx, num));
    Z3_dec_ref(z->ctx, num);
    Z3_ast den = Z3_get_denominator(z->ctx, AST(A));
    Z3_inc_ref(z->ctx, den);
    char *ds = strdup(Z3_get_numeral_string(z->ctx, den));
    Z3_dec_ref(z->ctx, den);
    VALUE r = rb_assoc_new(rb_str_new_cstr(ns ? ns : "0"), rb_str_new_cstr(ds ? ds : "1"));
    free(ns); free(ds);
    return r;
}

static VALUE
expr_decimal_string(VALUE self, VALUE precision)
{
    zobj *A = EXPR(self);
    unsigned p = NUM2UINT(precision);
    zenter(A->z);
    return z3_string(A->z, Z3_get_numeral_decimal_string(A->z->ctx, AST(A), p));
}

static VALUE
expr_bool_value(VALUE self)
{
    zobj *A = EXPR(self);
    zenter(A->z);
    switch (Z3_get_bool_value(A->z->ctx, AST(A))) {
      case Z3_L_TRUE: return Qtrue;
      case Z3_L_FALSE: return Qfalse;
      default: return Qnil;
    }
}

static VALUE
expr_string_value(VALUE self)
{
    zobj *A = EXPR(self);
    zctx *z = A->z;
    zenter(z);
    if (!Z3_is_string(z->ctx, AST(A))) return Qnil;
    unsigned n = Z3_get_string_length(z->ctx, AST(A));
    ZCHECK(z);
    VALUE buf;
    unsigned *cps = ALLOCV_N(unsigned, buf, n > 0 ? n : 1);
    Z3_get_string_contents(z->ctx, AST(A), n, cps);
    ZCHECK(z);
    VALUE str = rb_enc_str_new(NULL, 0, rb_utf8_encoding());
    for (unsigned i = 0; i < n; i++) rb_str_concat(str, UINT2NUM(cps[i]));
    ALLOCV_END(buf);
    return str;
}

static VALUE
expr_app_p(VALUE self)
{
    zobj *A = EXPR(self);
    zenter(A->z);
    return Z3_is_app(A->z->ctx, AST(A)) ? Qtrue : Qfalse;
}

static VALUE
expr_decl(VALUE self)
{
    zobj *A = EXPR(self);
    zenter(A->z);
    if (!Z3_is_app(A->z->ctx, AST(A))) return Qnil;
    return wrap_decl(A->z, A->context, Z3_get_app_decl(A->z->ctx, Z3_to_app(A->z->ctx, AST(A))));
}

static VALUE
expr_args(VALUE self)
{
    zobj *A = EXPR(self);
    zctx *z = A->z;
    zenter(z);
    if (!Z3_is_app(z->ctx, AST(A))) return rb_ary_new();
    Z3_app app = Z3_to_app(z->ctx, AST(A));
    unsigned n = Z3_get_app_num_args(z->ctx, app);
    VALUE ary = rb_ary_new_capa(n);
    for (unsigned i = 0; i < n; i++) {
        zenter(z);
        rb_ary_push(ary, wrap_expr(z, A->context, Z3_get_app_arg(z->ctx, app, i)));
    }
    RB_GC_GUARD(self);
    return ary;
}

/* Translation between contexts */

/* Wait until neither context is busy in another thread */
static void
zenter_two(zctx *a, zctx *b)
{
    do {
        zenter(a);
        zenter(b);
    } while (a->busy || b->busy);
}

/*
 * call-seq: translate(context) -> copy
 *
 * This expression, sort or declaration, copied into +context+
 */
static VALUE
ast_translate(VALUE self, VALUE target)
{
    zobj *A = rb_check_typeddata(self, RTYPEDDATA_TYPE(self));
    zctx *zt = get_zctx(target);
    if (A->z == zt) return self;
    zenter_two(A->z, zt);
    Z3_ast r = Z3_translate(A->z->ctx, AST(A), zt->ctx);
    ZCHECK(zt);
    ZCHECK(A->z);
    if (!r) rb_raise(eError, "Z3 could not translate this");
    Z3_inc_ref(zt->ctx, r);
    VALUE klass;
    const rb_data_type_t *type = RTYPEDDATA_TYPE(self);
    if (type == &expr_type) klass = expr_class(zt, r);
    else if (type == &sort_type) klass = Z3_get_sort_kind(zt->ctx, (Z3_sort)r) == Z3_DATATYPE_SORT ? cDatatypeSort : cSort;
    else klass = cFuncDecl;
    VALUE res = wrap(zt, target, klass, type, ZK_AST, r);
    RB_GC_GUARD(self);
    return res;
}

/* Zzz::Sort */

static VALUE
sort_to_s(VALUE self)
{
    zobj *S = SORT(self);
    zenter(S->z);
    return z3_string(S->z, Z3_sort_to_string(S->z->ctx, SORT_PTR(S)));
}

static VALUE
sort_kind(VALUE self)
{
    zobj *S = SORT(self);
    zenter(S->z);
    const char *k;
    switch (Z3_get_sort_kind(S->z->ctx, SORT_PTR(S))) {
      case Z3_UNINTERPRETED_SORT: k = "uninterpreted"; break;
      case Z3_BOOL_SORT: k = "bool"; break;
      case Z3_INT_SORT: k = "int"; break;
      case Z3_REAL_SORT: k = "real"; break;
      case Z3_BV_SORT: k = "bitvec"; break;
      case Z3_ARRAY_SORT: k = "array"; break;
      case Z3_DATATYPE_SORT: k = "datatype"; break;
      case Z3_RELATION_SORT: k = "relation"; break;
      case Z3_FINITE_DOMAIN_SORT: k = "finite_domain"; break;
      case Z3_FLOATING_POINT_SORT: k = "floating_point"; break;
      case Z3_ROUNDING_MODE_SORT: k = "rounding_mode"; break;
      case Z3_SEQ_SORT: k = Z3_is_string_sort(S->z->ctx, SORT_PTR(S)) ? "string" : "seq"; break;
      case Z3_RE_SORT: k = "regex"; break;
#ifdef HAVE_CONST_Z3_CHAR_SORT
      case Z3_CHAR_SORT: k = "char"; break;
#endif
      default: k = "unknown"; break;
    }
    return ID2SYM(rb_intern(k));
}

static VALUE
sort_name(VALUE self)
{
    zobj *S = SORT(self);
    zenter(S->z);
    return symbol_to_s(S->z, Z3_get_sort_name(S->z->ctx, SORT_PTR(S)));
}

static VALUE
sort_bv_size(VALUE self)
{
    zobj *S = SORT(self);
    zenter(S->z);
    unsigned n = Z3_get_bv_sort_size(S->z->ctx, SORT_PTR(S));
    ZCHECK(S->z);
    return UINT2NUM(n);
}

static VALUE
sort_domain(VALUE self)
{
    zobj *S = SORT(self);
    zenter(S->z);
    return wrap_sort(S->z, S->context, Z3_get_array_sort_domain(S->z->ctx, SORT_PTR(S)));
}

static VALUE
sort_range(VALUE self)
{
    zobj *S = SORT(self);
    zenter(S->z);
    return wrap_sort(S->z, S->context, Z3_get_array_sort_range(S->z->ctx, SORT_PTR(S)));
}

static VALUE
sort_constructors(VALUE self)
{
    zobj *S = SORT(self);
    zctx *z = S->z;
    zenter(z);
    unsigned n = Z3_get_datatype_sort_num_constructors(z->ctx, SORT_PTR(S));
    ZCHECK(z);
    VALUE ary = rb_ary_new_capa(n);
    for (unsigned i = 0; i < n; i++) {
        zenter(z);
        rb_ary_push(ary, wrap_decl(z, S->context, Z3_get_datatype_sort_constructor(z->ctx, SORT_PTR(S), i)));
    }
    RB_GC_GUARD(self);
    return ary;
}

static VALUE
sort_recognizers(VALUE self)
{
    zobj *S = SORT(self);
    zctx *z = S->z;
    zenter(z);
    unsigned n = Z3_get_datatype_sort_num_constructors(z->ctx, SORT_PTR(S));
    ZCHECK(z);
    VALUE ary = rb_ary_new_capa(n);
    for (unsigned i = 0; i < n; i++) {
        zenter(z);
        rb_ary_push(ary, wrap_decl(z, S->context, Z3_get_datatype_sort_recognizer(z->ctx, SORT_PTR(S), i)));
    }
    RB_GC_GUARD(self);
    return ary;
}

/* The field accessors of constructor +idx+ */
static VALUE
sort_accessors(VALUE self, VALUE idx)
{
    zobj *S = SORT(self);
    zctx *z = S->z;
    unsigned i = NUM2UINT(idx);
    zenter(z);
    unsigned n = Z3_get_datatype_sort_num_constructors(z->ctx, SORT_PTR(S));
    ZCHECK(z);
    if (i >= n) rb_raise(rb_eIndexError, "constructor %u out of range", i);
    Z3_func_decl c = Z3_get_datatype_sort_constructor(z->ctx, SORT_PTR(S), i);
    ZCHECK(z);
    unsigned arity = Z3_get_arity(z->ctx, c);
    VALUE ary = rb_ary_new_capa(arity);
    for (unsigned j = 0; j < arity; j++) {
        zenter(z);
        rb_ary_push(ary, wrap_decl(z, S->context, Z3_get_datatype_sort_constructor_accessor(z->ctx, SORT_PTR(S), i, j)));
    }
    RB_GC_GUARD(self);
    return ary;
}

/* Zzz::FuncDecl */

static VALUE
decl_to_s(VALUE self)
{
    zobj *D = DECL(self);
    zenter(D->z);
    return z3_string(D->z, Z3_func_decl_to_string(D->z->ctx, DECL_PTR(D)));
}

static VALUE
decl_name(VALUE self)
{
    zobj *D = DECL(self);
    zenter(D->z);
    return symbol_to_s(D->z, Z3_get_decl_name(D->z->ctx, DECL_PTR(D)));
}

static VALUE
decl_arity(VALUE self)
{
    zobj *D = DECL(self);
    zenter(D->z);
    return UINT2NUM(Z3_get_arity(D->z->ctx, DECL_PTR(D)));
}

static VALUE
decl_domain(VALUE self)
{
    zobj *D = DECL(self);
    zctx *z = D->z;
    zenter(z);
    unsigned n = Z3_get_domain_size(z->ctx, DECL_PTR(D));
    VALUE ary = rb_ary_new_capa(n);
    for (unsigned i = 0; i < n; i++) {
        zenter(z);
        rb_ary_push(ary, wrap_sort(z, D->context, Z3_get_domain(z->ctx, DECL_PTR(D), i)));
    }
    RB_GC_GUARD(self);
    return ary;
}

static VALUE
decl_range(VALUE self)
{
    zobj *D = DECL(self);
    zenter(D->z);
    return wrap_sort(D->z, D->context, Z3_get_range(D->z->ctx, DECL_PTR(D)));
}

static VALUE
decl_uninterpreted_p(VALUE self)
{
    zobj *D = DECL(self);
    zenter(D->z);
    return Z3_get_decl_kind(D->z->ctx, DECL_PTR(D)) == Z3_OP_UNINTERPRETED ? Qtrue : Qfalse;
}

/* Zzz::Solver */

#define SOLVER(v) get_zobj((v), &solver_type)
#define SOLVER_PTR(o) ((Z3_solver)(o)->ptr)

static VALUE
solver_add(VALUE self, VALUE e)
{
    zobj *S = SOLVER(self), *E = EXPR(e);
    same_context(S, E);
    zenter(S->z);
    Z3_solver_assert(S->z->ctx, SOLVER_PTR(S), AST(E));
    ZCHECK(S->z);
    RB_GC_GUARD(e);
    return self;
}

static VALUE
solver_add_tracked(VALUE self, VALUE e, VALUE label)
{
    zobj *S = SOLVER(self), *E = EXPR(e), *L = EXPR(label);
    same_context(S, E); same_context(S, L);
    zenter(S->z);
    Z3_solver_assert_and_track(S->z->ctx, SOLVER_PTR(S), AST(E), AST(L));
    ZCHECK(S->z);
    RB_GC_GUARD(e); RB_GC_GUARD(label);
    return self;
}

typedef struct {
    nogvl_result r;
    Z3_solver solver;
    Z3_optimize optimize;
    unsigned n;
    Z3_ast *assumptions;
    Z3_lbool result;
} check_args;

static void *
solver_check_nogvl(void *p)
{
    check_args *a = p;
    Z3_context c = a->r.z->ctx;
    a->result = a->n ? Z3_solver_check_assumptions(c, a->solver, a->n, a->assumptions)
                     : Z3_solver_check(c, a->solver);
    nogvl_capture_error(&a->r);
    return NULL;
}

static VALUE
solver_check(VALUE self, VALUE assumptions)
{
    zobj *S = SOLVER(self);
    VALUE buf;
    check_args a;
    memset(&a, 0, sizeof(a));
    a.r.z = S->z;
    a.solver = SOLVER_PTR(S);
    a.assumptions = ast_array(assumptions, &expr_type, S->z, &buf, &a.n);
    run_nogvl(S->z, solver_check_nogvl, &a.r);
    ALLOCV_END(buf);
    RB_GC_GUARD(assumptions); RB_GC_GUARD(self);
    return lbool_to_sym(a.result);
}

static VALUE
solver_model(VALUE self)
{
    zobj *S = SOLVER(self);
    zenter(S->z);
    Z3_model m = Z3_solver_get_model(S->z->ctx, SOLVER_PTR(S));
    ZCHECK(S->z);
    Z3_model_inc_ref(S->z->ctx, m);
    return wrap(S->z, S->context, cModel, &model_type, ZK_MODEL, m);
}

static VALUE
solver_push(VALUE self)
{
    zobj *S = SOLVER(self);
    zenter(S->z);
    Z3_solver_push(S->z->ctx, SOLVER_PTR(S));
    ZCHECK(S->z);
    return self;
}

static VALUE
solver_pop(VALUE self, VALUE n)
{
    zobj *S = SOLVER(self);
    unsigned k = NUM2UINT(n);
    zenter(S->z);
    if (k > Z3_solver_get_num_scopes(S->z->ctx, SOLVER_PTR(S))) {
        rb_raise(eError, "cannot pop %u scopes, only %u pushed", k, Z3_solver_get_num_scopes(S->z->ctx, SOLVER_PTR(S)));
    }
    Z3_solver_pop(S->z->ctx, SOLVER_PTR(S), k);
    ZCHECK(S->z);
    return self;
}

static VALUE
solver_num_scopes(VALUE self)
{
    zobj *S = SOLVER(self);
    zenter(S->z);
    return UINT2NUM(Z3_solver_get_num_scopes(S->z->ctx, SOLVER_PTR(S)));
}

static VALUE
solver_reset(VALUE self)
{
    zobj *S = SOLVER(self);
    zenter(S->z);
    Z3_solver_reset(S->z->ctx, SOLVER_PTR(S));
    ZCHECK(S->z);
    return self;
}

static VALUE
solver_assertions(VALUE self)
{
    zobj *S = SOLVER(self);
    zenter(S->z);
    return ast_vector_to_a(S->z, S->context, Z3_solver_get_assertions(S->z->ctx, SOLVER_PTR(S)));
}

static VALUE
solver_unsat_core(VALUE self)
{
    zobj *S = SOLVER(self);
    zenter(S->z);
    return ast_vector_to_a(S->z, S->context, Z3_solver_get_unsat_core(S->z->ctx, SOLVER_PTR(S)));
}

static VALUE
solver_reason_unknown(VALUE self)
{
    zobj *S = SOLVER(self);
    zenter(S->z);
    return z3_string(S->z, Z3_solver_get_reason_unknown(S->z->ctx, SOLVER_PTR(S)));
}

static VALUE
solver_statistics(VALUE self)
{
    zobj *S = SOLVER(self);
    zenter(S->z);
    return stats_to_h(S->z, Z3_solver_get_statistics(S->z->ctx, SOLVER_PTR(S)));
}

static VALUE
solver_to_s(VALUE self)
{
    zobj *S = SOLVER(self);
    zenter(S->z);
    return z3_string(S->z, Z3_solver_to_string(S->z->ctx, SOLVER_PTR(S)));
}

static VALUE
solver_from_string(VALUE self, VALUE str)
{
    zobj *S = SOLVER(self);
    const char *s = StringValueCStr(str);
    zenter(S->z);
    Z3_solver_from_string(S->z->ctx, SOLVER_PTR(S), s);
    ZCHECK(S->z);
    RB_GC_GUARD(str);
    return self;
}

static VALUE
solver_set_params(VALUE self, VALUE params)
{
    zobj *S = SOLVER(self);
    VALUE pairs = params_collect(params);
    zenter(S->z);
    Z3_params p = params_build_z3(S->z, pairs, Z3_solver_get_param_descrs(S->z->ctx, SOLVER_PTR(S)));
    Z3_solver_set_params(S->z->ctx, SOLVER_PTR(S), p);
    Z3_error_code e = Z3_get_error_code(S->z->ctx);
    char *msg = e != Z3_OK ? take_error(S->z, e) : NULL;
    Z3_params_dec_ref(S->z->ctx, p);
    if (msg) raise_taken(e, msg);
    return self;
}

static VALUE
solver_translate(VALUE self, VALUE target)
{
    zobj *S = SOLVER(self);
    zctx *zt = get_zctx(target);
    zenter_two(S->z, zt);
    Z3_solver r = Z3_solver_translate(S->z->ctx, SOLVER_PTR(S), zt->ctx);
    ZCHECK(zt);
    ZCHECK(S->z);
    Z3_solver_inc_ref(zt->ctx, r);
    VALUE obj = wrap(zt, target, cSolver, &solver_type, ZK_SOLVER, r);
    /* The copy's parameters don't necessarily carry ctrl_c over */
    Z3_params p = params_build_z3(zt, rb_ary_new(), Z3_solver_get_param_descrs(zt->ctx, r));
    Z3_solver_set_params(zt->ctx, r, p);
    Z3_error_code e = Z3_get_error_code(zt->ctx);
    char *msg = e != Z3_OK ? take_error(zt, e) : NULL;
    Z3_params_dec_ref(zt->ctx, p);
    if (msg) raise_taken(e, msg);
    RB_GC_GUARD(self);
    return obj;
}

/* Safe from any thread, and only stops this solver */
static VALUE
solver_interrupt(VALUE self)
{
    zobj *S = SOLVER(self);
    Z3_solver_interrupt(S->z->ctx, SOLVER_PTR(S));
    return Qnil;
}

/* Zzz::Optimize */

#define OPT(v) get_zobj((v), &optimize_type)
#define OPT_PTR(o) ((Z3_optimize)(o)->ptr)

static VALUE
optimize_add(VALUE self, VALUE e)
{
    zobj *O = OPT(self), *E = EXPR(e);
    same_context(O, E);
    zenter(O->z);
    Z3_optimize_assert(O->z->ctx, OPT_PTR(O), AST(E));
    ZCHECK(O->z);
    RB_GC_GUARD(e);
    return self;
}

static VALUE
optimize_add_soft(VALUE self, VALUE e, VALUE weight, VALUE group)
{
    zobj *O = OPT(self), *E = EXPR(e);
    same_context(O, E);
    const char *w = StringValueCStr(weight);
    zenter(O->z);
    unsigned idx = Z3_optimize_assert_soft(O->z->ctx, OPT_PTR(O), AST(E), w, make_symbol(O->z, group));
    ZCHECK(O->z);
    RB_GC_GUARD(e); RB_GC_GUARD(weight);
    return UINT2NUM(idx);
}

static VALUE
optimize_objective(VALUE self, VALUE e, VALUE maximize)
{
    zobj *O = OPT(self), *E = EXPR(e);
    same_context(O, E);
    zenter(O->z);
    unsigned idx = RTEST(maximize) ? Z3_optimize_maximize(O->z->ctx, OPT_PTR(O), AST(E))
                                   : Z3_optimize_minimize(O->z->ctx, OPT_PTR(O), AST(E));
    ZCHECK(O->z);
    RB_GC_GUARD(e);
    return UINT2NUM(idx);
}

static void *
optimize_check_nogvl(void *p)
{
    check_args *a = p;
    a->result = Z3_optimize_check(a->r.z->ctx, a->optimize, a->n, a->assumptions);
    nogvl_capture_error(&a->r);
    return NULL;
}

static VALUE
optimize_check(VALUE self, VALUE assumptions)
{
    zobj *O = OPT(self);
    VALUE buf;
    check_args a;
    memset(&a, 0, sizeof(a));
    a.r.z = O->z;
    a.optimize = OPT_PTR(O);
    a.assumptions = ast_array(assumptions, &expr_type, O->z, &buf, &a.n);
    run_nogvl(O->z, optimize_check_nogvl, &a.r);
    ALLOCV_END(buf);
    RB_GC_GUARD(assumptions); RB_GC_GUARD(self);
    return lbool_to_sym(a.result);
}

static VALUE
optimize_model(VALUE self)
{
    zobj *O = OPT(self);
    zenter(O->z);
    Z3_model m = Z3_optimize_get_model(O->z->ctx, OPT_PTR(O));
    ZCHECK(O->z);
    Z3_model_inc_ref(O->z->ctx, m);
    return wrap(O->z, O->context, cModel, &model_type, ZK_MODEL, m);
}

static VALUE
optimize_bound(VALUE self, VALUE idx, VALUE upper)
{
    zobj *O = OPT(self);
    unsigned i = NUM2UINT(idx);
    zenter(O->z);
    Z3_ast r = RTEST(upper) ? Z3_optimize_get_upper(O->z->ctx, OPT_PTR(O), i)
                            : Z3_optimize_get_lower(O->z->ctx, OPT_PTR(O), i);
    return wrap_expr(O->z, O->context, r);
}

static VALUE
optimize_push(VALUE self)
{
    zobj *O = OPT(self);
    zenter(O->z);
    Z3_optimize_push(O->z->ctx, OPT_PTR(O));
    ZCHECK(O->z);
    return self;
}

static VALUE
optimize_pop(VALUE self)
{
    zobj *O = OPT(self);
    zenter(O->z);
    Z3_optimize_pop(O->z->ctx, OPT_PTR(O));
    ZCHECK(O->z);
    return self;
}

static VALUE
optimize_assertions(VALUE self)
{
    zobj *O = OPT(self);
    zenter(O->z);
    return ast_vector_to_a(O->z, O->context, Z3_optimize_get_assertions(O->z->ctx, OPT_PTR(O)));
}

static VALUE
optimize_unsat_core(VALUE self)
{
    zobj *O = OPT(self);
    zenter(O->z);
    return ast_vector_to_a(O->z, O->context, Z3_optimize_get_unsat_core(O->z->ctx, OPT_PTR(O)));
}

static VALUE
optimize_reason_unknown(VALUE self)
{
    zobj *O = OPT(self);
    zenter(O->z);
    return z3_string(O->z, Z3_optimize_get_reason_unknown(O->z->ctx, OPT_PTR(O)));
}

static VALUE
optimize_statistics(VALUE self)
{
    zobj *O = OPT(self);
    zenter(O->z);
    return stats_to_h(O->z, Z3_optimize_get_statistics(O->z->ctx, OPT_PTR(O)));
}

static VALUE
optimize_to_s(VALUE self)
{
    zobj *O = OPT(self);
    zenter(O->z);
    return z3_string(O->z, Z3_optimize_to_string(O->z->ctx, OPT_PTR(O)));
}

#ifdef HAVE_Z3_OPTIMIZE_TRANSLATE
static VALUE
optimize_translate(VALUE self, VALUE target)
{
    zobj *O = OPT(self);
    zctx *zt = get_zctx(target);
    zenter_two(O->z, zt);
    Z3_optimize r = Z3_optimize_translate(O->z->ctx, OPT_PTR(O), zt->ctx);
    ZCHECK(zt);
    ZCHECK(O->z);
    Z3_optimize_inc_ref(zt->ctx, r);
    VALUE obj = wrap(zt, target, cOptimize, &optimize_type, ZK_OPTIMIZE, r);
    Z3_params p = params_build_z3(zt, rb_ary_new(), Z3_optimize_get_param_descrs(zt->ctx, r));
    Z3_optimize_set_params(zt->ctx, r, p);
    Z3_error_code e = Z3_get_error_code(zt->ctx);
    char *msg = e != Z3_OK ? take_error(zt, e) : NULL;
    Z3_params_dec_ref(zt->ctx, p);
    if (msg) raise_taken(e, msg);
    RB_GC_GUARD(self);
    return obj;
}
#else
static VALUE
optimize_translate(VALUE self, VALUE target)
{
    rb_raise(rb_eNotImpError, "Optimize#translate needs Z3 4.16 or newer (this is %s)", Z3_get_full_version());
}
#endif

static VALUE
optimize_set_params(VALUE self, VALUE params)
{
    zobj *O = OPT(self);
    VALUE pairs = params_collect(params);
    zenter(O->z);
    Z3_params p = params_build_z3(O->z, pairs, Z3_optimize_get_param_descrs(O->z->ctx, OPT_PTR(O)));
    Z3_optimize_set_params(O->z->ctx, OPT_PTR(O), p);
    Z3_error_code e = Z3_get_error_code(O->z->ctx);
    char *msg = e != Z3_OK ? take_error(O->z, e) : NULL;
    Z3_params_dec_ref(O->z->ctx, p);
    if (msg) raise_taken(e, msg);
    return self;
}

/* Zzz::Model */

#define MODEL(v) get_zobj((v), &model_type)
#define MODEL_PTR(o) ((Z3_model)(o)->ptr)

static VALUE
model_eval(VALUE self, VALUE e, VALUE completion)
{
    zobj *M = MODEL(self), *E = EXPR(e);
    same_context(M, E);
    zenter(M->z);
    Z3_ast out = NULL;
    bool ok = Z3_model_eval(M->z->ctx, MODEL_PTR(M), AST(E), RTEST(completion), &out);
    ZCHECK(M->z);
    if (!ok || !out) rb_raise(eError, "could not evaluate expression in model");
    VALUE r = wrap_expr(M->z, M->context, out);
    RB_GC_GUARD(e);
    return r;
}

/* [[FuncDecl, Expr], ...] for each constant the model assigns */
static VALUE
model_consts(VALUE self)
{
    zobj *M = MODEL(self);
    zctx *z = M->z;
    zenter(z);
    unsigned n = Z3_model_get_num_consts(z->ctx, MODEL_PTR(M));
    VALUE ary = rb_ary_new_capa(n);
    for (unsigned i = 0; i < n; i++) {
        zenter(z);
        VALUE decl = wrap_decl(z, M->context, Z3_model_get_const_decl(z->ctx, MODEL_PTR(M), i));
        zobj *D = DECL(decl);
        zenter(z);
        VALUE val = wrap_expr(z, M->context, Z3_model_get_const_interp(z->ctx, MODEL_PTR(M), DECL_PTR(D)));
        rb_ary_push(ary, rb_assoc_new(decl, val));
    }
    RB_GC_GUARD(self);
    return ary;
}

/* [[FuncDecl, [[args, value], ...], else_value], ...] for each function */
static VALUE
model_funcs(VALUE self)
{
    zobj *M = MODEL(self);
    zctx *z = M->z;
    zenter(z);
    unsigned n = Z3_model_get_num_funcs(z->ctx, MODEL_PTR(M));
    VALUE ary = rb_ary_new_capa(n);
    for (unsigned i = 0; i < n; i++) {
        zenter(z);
        VALUE decl = wrap_decl(z, M->context, Z3_model_get_func_decl(z->ctx, MODEL_PTR(M), i));
        zobj *D = DECL(decl);
        zenter(z);
        Z3_func_interp fi = Z3_model_get_func_interp(z->ctx, MODEL_PTR(M), DECL_PTR(D));
        ZCHECK(z);
        if (!fi) continue;
        Z3_func_interp_inc_ref(z->ctx, fi);
        /* Take references to everything before any allocation */
        unsigned ne = Z3_func_interp_get_num_entries(z->ctx, fi);
        unsigned arity = Z3_func_interp_get_arity(z->ctx, fi);
        size_t total = (size_t)ne * (arity + 1) + 1;
        Z3_ast *asts = ALLOC_N(Z3_ast, total);
        size_t k = 0;
        for (unsigned j = 0; j < ne; j++) {
            Z3_func_entry fe = Z3_func_interp_get_entry(z->ctx, fi, j);
            Z3_func_entry_inc_ref(z->ctx, fe);
            for (unsigned a = 0; a < arity; a++) {
                asts[k] = Z3_func_entry_get_arg(z->ctx, fe, a);
                Z3_inc_ref(z->ctx, asts[k]); k++;
            }
            asts[k] = Z3_func_entry_get_value(z->ctx, fe);
            Z3_inc_ref(z->ctx, asts[k]); k++;
            Z3_func_entry_dec_ref(z->ctx, fe);
        }
        asts[k] = Z3_func_interp_get_else(z->ctx, fi);
        Z3_inc_ref(z->ctx, asts[k]);
        Z3_func_interp_dec_ref(z->ctx, fi);
        /* Each wrapper takes over one of the references taken above */
        VALUE entries = rb_ary_new_capa(ne);
        k = 0;
        for (unsigned j = 0; j < ne; j++) {
            VALUE args = rb_ary_new_capa(arity);
            for (unsigned a = 0; a < arity; a++, k++) {
                rb_ary_push(args, wrap(z, M->context, expr_class(z, asts[k]), &expr_type, ZK_AST, asts[k]));
                asts[k] = NULL;
            }
            VALUE val = wrap(z, M->context, expr_class(z, asts[k]), &expr_type, ZK_AST, asts[k]);
            asts[k++] = NULL;
            rb_ary_push(entries, rb_assoc_new(args, val));
        }
        VALUE els = wrap(z, M->context, expr_class(z, asts[k]), &expr_type, ZK_AST, asts[k]);
        xfree(asts);
        rb_ary_push(ary, rb_ary_new_from_args(3, decl, entries, els));
    }
    RB_GC_GUARD(self);
    return ary;
}

static VALUE
model_translate(VALUE self, VALUE target)
{
    zobj *M = MODEL(self);
    zctx *zt = get_zctx(target);
    zenter_two(M->z, zt);
    Z3_model r = Z3_model_translate(M->z->ctx, MODEL_PTR(M), zt->ctx);
    ZCHECK(zt);
    ZCHECK(M->z);
    Z3_model_inc_ref(zt->ctx, r);
    VALUE obj = wrap(zt, target, cModel, &model_type, ZK_MODEL, r);
    RB_GC_GUARD(self);
    return obj;
}

static VALUE
model_to_s(VALUE self)
{
    zobj *M = MODEL(self);
    zenter(M->z);
    return z3_string(M->z, Z3_model_to_string(M->z->ctx, MODEL_PTR(M)));
}

/* Module functions */

static VALUE
zzz_version(VALUE self)
{
    unsigned a, b, c, d;
    Z3_get_version(&a, &b, &c, &d);
    return rb_sprintf("%u.%u.%u.%u", a, b, c, d);
}

static VALUE
zzz_full_version(VALUE self)
{
    return rb_str_new_cstr(Z3_get_full_version());
}

static VALUE
zzz_set_param(VALUE self, VALUE name, VALUE value)
{
    VALUE k = SYMBOL_P(name) ? rb_sym2str(name) : StringValue(name);
    VALUE v = (value == Qtrue || value == Qfalse) ? rb_obj_as_string(value) : rb_String(value);
    Z3_global_param_set(StringValueCStr(k), StringValueCStr(v));
    return value;
}

static VALUE
zzz_get_param(VALUE self, VALUE name)
{
    VALUE k = SYMBOL_P(name) ? rb_sym2str(name) : StringValue(name);
    Z3_string out = NULL;
    if (!Z3_global_param_get(StringValueCStr(k), &out) || !out) return Qnil;
    return rb_str_new_cstr(out);
}

void
Init_zzz(void)
{
    mZzz = rb_define_module("Zzz");
    eError = rb_define_class_under(mZzz, "Error", rb_eStandardError);
    eSortError = rb_define_class_under(mZzz, "SortError", eError);
    eParseError = rb_define_class_under(mZzz, "ParseError", eError);

    rb_define_module_function(mZzz, "z3_version", zzz_version, 0);
    rb_define_module_function(mZzz, "z3_full_version", zzz_full_version, 0);
    rb_define_module_function(mZzz, "set_param", zzz_set_param, 2);
    rb_define_module_function(mZzz, "get_param", zzz_get_param, 1);

    cContext = rb_define_class_under(mZzz, "Context", rb_cObject);
    rb_define_alloc_func(cContext, context_alloc);
    rb_define_method(cContext, "initialize", context_initialize, -1);
    rb_define_singleton_method(cContext, "live_count", context_s_live_count, 0);
    rb_define_method(cContext, "interrupt", context_interrupt, 0);
    rb_define_method(cContext, "bool_sort", context_bool_sort, 0);
    rb_define_method(cContext, "int_sort", context_int_sort, 0);
    rb_define_method(cContext, "real_sort", context_real_sort, 0);
    rb_define_method(cContext, "string_sort", context_string_sort, 0);
    rb_define_method(cContext, "bitvec_sort", context_bitvec_sort, 1);
    rb_define_method(cContext, "array_sort", context_array_sort, 2);
    rb_define_method(cContext, "seq_sort", context_seq_sort, 1);
    rb_define_method(cContext, "uninterpreted_sort", context_uninterpreted_sort, 1);
    rb_define_method(cContext, "_enum_sort", context_enum_sort, 2);
    rb_define_method(cContext, "_datatypes", context_datatypes, 2);
    rb_define_method(cContext, "const", context_const, 2);
    rb_define_method(cContext, "fresh_const", context_fresh_const, 2);
    rb_define_method(cContext, "_numeral", context_numeral, 2);
    rb_define_method(cContext, "bool_val", context_bool_val, 1);
    rb_define_method(cContext, "string_val", context_string_val, 1);
    rb_define_method(cContext, "_func_decl", context_func_decl, 3);
    rb_define_method(cContext, "parse_smt2", context_parse_smt2, 1);
    rb_define_method(cContext, "_solver", context_solver, 2);
    rb_define_method(cContext, "_optimize", context_optimize, 1);

    mNative = rb_define_module_under(mZzz, "Native");
#define REG(fn, n) rb_define_module_function(mNative, #fn, n_##fn, n);
#define REG_UN(fn) REG(fn, 1)
#define REG_BIN(fn) REG(fn, 2)
#define REG_TERN(fn) REG(fn, 3)
#define REG_NARY(fn) REG(fn, 1)
    UNOPS(REG_UN)
    BINOPS(REG_BIN)
    TERNOPS(REG_TERN)
    NARYOPS(REG_NARY)
    REG(mk_zero_ext, 2)
    REG(mk_sign_ext, 2)
    REG(mk_int2bv, 2)
    REG(mk_rotate_left, 2)
    REG(mk_rotate_right, 2)
    REG(mk_extract, 3)
    REG(mk_bv2int, 2)
    REG(mk_re_loop, 3)
    REG(mk_re_power, 2)
    REG(mk_re_empty, 1)
    REG(mk_re_full, 1)
    REG(mk_re_allchar, 1)
    REG(mk_atmost, 2)
    REG(mk_atleast, 2)
    REG(mk_pble, 3)
    REG(mk_pbge, 3)
    REG(mk_pbeq, 3)
    REG(mk_const_array, 2)
    REG(mk_app, 2)
    REG(mk_forall_const, 2)
    REG(mk_exists_const, 2)
    REG(substitute, 3)
    REG(simplify, 2)

    cExpr = rb_define_class_under(mZzz, "Expr", rb_cObject);
    rb_undef_alloc_func(cExpr);
    rb_define_method(cExpr, "to_s", expr_to_s, 0);
    rb_define_method(cExpr, "sort", expr_sort, 0);
    rb_define_method(cExpr, "hash", ast_hash, 0);
    rb_define_method(cExpr, "eql?", ast_eql, 1);
    rb_define_method(cExpr, "context", ast_context, 0);
    rb_define_method(cExpr, "translate", ast_translate, 1);
    rb_define_method(cExpr, "ast_kind", expr_ast_kind, 0);
    rb_define_method(cExpr, "numeral?", expr_numeral_p, 0);
    rb_define_method(cExpr, "algebraic?", expr_algebraic_p, 0);
    rb_define_method(cExpr, "app?", expr_app_p, 0);
    rb_define_method(cExpr, "decl", expr_decl, 0);
    rb_define_method(cExpr, "args", expr_args, 0);
    rb_define_private_method(cExpr, "_numeral_string", expr_numeral_string, 0);
    rb_define_private_method(cExpr, "_rational_parts", expr_rational_parts, 0);
    rb_define_private_method(cExpr, "_decimal_string", expr_decimal_string, 1);
    rb_define_private_method(cExpr, "_bool_value", expr_bool_value, 0);
    rb_define_private_method(cExpr, "_string_value", expr_string_value, 0);

    cBoolExpr = rb_define_class_under(mZzz, "BoolExpr", cExpr);
    VALUE cArithExpr = rb_define_class_under(mZzz, "ArithExpr", cExpr);
    cIntExpr = rb_define_class_under(mZzz, "IntExpr", cArithExpr);
    cRealExpr = rb_define_class_under(mZzz, "RealExpr", cArithExpr);
    cBitVecExpr = rb_define_class_under(mZzz, "BitVecExpr", cExpr);
    cArrayExpr = rb_define_class_under(mZzz, "ArrayExpr", cExpr);
    cSeqExpr = rb_define_class_under(mZzz, "SeqExpr", cExpr);
    cStringExpr = rb_define_class_under(mZzz, "StringExpr", cSeqExpr);
    cDatatypeExpr = rb_define_class_under(mZzz, "DatatypeExpr", cExpr);
    cRegexExpr = rb_define_class_under(mZzz, "RegexExpr", cExpr);

    cSort = rb_define_class_under(mZzz, "Sort", rb_cObject);
    rb_undef_alloc_func(cSort);
    rb_define_method(cSort, "to_s", sort_to_s, 0);
    rb_define_method(cSort, "kind", sort_kind, 0);
    rb_define_method(cSort, "name", sort_name, 0);
    rb_define_method(cSort, "hash", ast_hash, 0);
    rb_define_method(cSort, "eql?", ast_eql, 1);
    rb_define_method(cSort, "==", ast_eql, 1);
    rb_define_method(cSort, "context", ast_context, 0);
    rb_define_method(cSort, "translate", ast_translate, 1);
    rb_define_method(cSort, "_bv_size", sort_bv_size, 0);
    rb_define_method(cSort, "_domain", sort_domain, 0);
    rb_define_method(cSort, "_range", sort_range, 0);
    rb_define_method(cSort, "_constructors", sort_constructors, 0);
    rb_define_method(cSort, "_recognizers", sort_recognizers, 0);
    rb_define_method(cSort, "_accessors", sort_accessors, 1);

    cDatatypeSort = rb_define_class_under(mZzz, "DatatypeSort", cSort);

    cFuncDecl = rb_define_class_under(mZzz, "FuncDecl", rb_cObject);
    rb_undef_alloc_func(cFuncDecl);
    rb_define_method(cFuncDecl, "to_s", decl_to_s, 0);
    rb_define_method(cFuncDecl, "name", decl_name, 0);
    rb_define_method(cFuncDecl, "arity", decl_arity, 0);
    rb_define_method(cFuncDecl, "domain", decl_domain, 0);
    rb_define_method(cFuncDecl, "range", decl_range, 0);
    rb_define_method(cFuncDecl, "uninterpreted?", decl_uninterpreted_p, 0);
    rb_define_method(cFuncDecl, "hash", ast_hash, 0);
    rb_define_method(cFuncDecl, "eql?", ast_eql, 1);
    rb_define_method(cFuncDecl, "==", ast_eql, 1);
    rb_define_method(cFuncDecl, "context", ast_context, 0);
    rb_define_method(cFuncDecl, "translate", ast_translate, 1);

    cSolver = rb_define_class_under(mZzz, "Solver", rb_cObject);
    rb_undef_alloc_func(cSolver);
    rb_define_method(cSolver, "context", ast_context, 0);
    rb_define_private_method(cSolver, "_add", solver_add, 1);
    rb_define_private_method(cSolver, "_add_tracked", solver_add_tracked, 2);
    rb_define_private_method(cSolver, "_check", solver_check, 1);
    rb_define_private_method(cSolver, "_model", solver_model, 0);
    rb_define_private_method(cSolver, "_push", solver_push, 0);
    rb_define_private_method(cSolver, "_pop", solver_pop, 1);
    rb_define_method(cSolver, "num_scopes", solver_num_scopes, 0);
    rb_define_private_method(cSolver, "_reset", solver_reset, 0);
    rb_define_method(cSolver, "assertions", solver_assertions, 0);
    rb_define_method(cSolver, "unsat_core", solver_unsat_core, 0);
    rb_define_method(cSolver, "reason_unknown", solver_reason_unknown, 0);
    rb_define_method(cSolver, "statistics", solver_statistics, 0);
    rb_define_method(cSolver, "to_smt2", solver_to_s, 0);
    rb_define_private_method(cSolver, "_from_smt2", solver_from_string, 1);
    rb_define_private_method(cSolver, "_set_params", solver_set_params, 1);
    rb_define_method(cSolver, "interrupt", solver_interrupt, 0);
    rb_define_private_method(cSolver, "_translate", solver_translate, 1);

    cOptimize = rb_define_class_under(mZzz, "Optimize", rb_cObject);
    rb_undef_alloc_func(cOptimize);
    rb_define_method(cOptimize, "context", ast_context, 0);
    rb_define_private_method(cOptimize, "_add", optimize_add, 1);
    rb_define_private_method(cOptimize, "_add_soft", optimize_add_soft, 3);
    rb_define_private_method(cOptimize, "_objective", optimize_objective, 2);
    rb_define_private_method(cOptimize, "_check", optimize_check, 1);
    rb_define_private_method(cOptimize, "_model", optimize_model, 0);
    rb_define_private_method(cOptimize, "_bound", optimize_bound, 2);
    rb_define_private_method(cOptimize, "_push", optimize_push, 0);
    rb_define_private_method(cOptimize, "_pop", optimize_pop, 0);
    rb_define_method(cOptimize, "assertions", optimize_assertions, 0);
    rb_define_method(cOptimize, "unsat_core", optimize_unsat_core, 0);
    rb_define_method(cOptimize, "reason_unknown", optimize_reason_unknown, 0);
    rb_define_method(cOptimize, "statistics", optimize_statistics, 0);
    rb_define_method(cOptimize, "to_smt2", optimize_to_s, 0);
    rb_define_private_method(cOptimize, "_set_params", optimize_set_params, 1);
    rb_define_private_method(cOptimize, "_translate", optimize_translate, 1);

    cModel = rb_define_class_under(mZzz, "Model", rb_cObject);
    rb_undef_alloc_func(cModel);
    rb_define_method(cModel, "context", ast_context, 0);
    rb_define_private_method(cModel, "_eval", model_eval, 2);
    rb_define_private_method(cModel, "_consts", model_consts, 0);
    rb_define_private_method(cModel, "_funcs", model_funcs, 0);
    rb_define_method(cModel, "to_s", model_to_s, 0);
    rb_define_method(cModel, "translate", model_translate, 1);

    (void)zobj_alloc;
}
