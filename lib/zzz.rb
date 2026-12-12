require_relative "zzz/version"
require_relative "zzz/zzz"
require_relative "zzz/context"
require_relative "zzz/expr"
require_relative "zzz/sort"
require_relative "zzz/datatype"
require_relative "zzz/regex"
require_relative "zzz/func_decl"
require_relative "zzz/solver"
require_relative "zzz/optimize"
require_relative "zzz/model"

# Ruby bindings for the Z3 SMT solver.
#
#   x, y = Zzz.ints("x y")
#   Zzz.solve((x + y).eq(10), (x - y).eq(4)) # => #<Zzz::Model x=7 y=3>
#
# Everything here uses Zzz.context, a context created on first use. Code that
# wants a context of its own calls the same methods on a Zzz::Context.
module Zzz
  class Error
    # The Z3_error_code Z3 reported, as an Integer
    attr_reader :code
  end

  @context_lock = Thread::Mutex.new

  class << self
    # The context everything in the Zzz module works in
    def context
      @context || @context_lock.synchronize { @context ||= Context.new }
    end

    DELEGATED = %i[
      bool int real string bitvec bools ints reals strings bitvecs const fresh
      array function enum datatype datatypes record
      bool_sort int_sort real_sort string_sort bitvec_sort array_sort seq_sort
      uninterpreted_sort
      val bool_val int_val real_val bitvec_val string_val const_array
      true false and or not xor implies ite distinct sum product concat
      forall exists solve parse_smt2 interrupt
      re re_range re_any re_all re_empty at_most at_least exactly pb_le pb_ge pb_eq
    ].freeze

    DELEGATED.each do |name|
      define_method(name) { |*args, **kw, &blk| context.public_send(name, *args, **kw, &blk) }
    end

    # Z3's own normal form for +expr+. See Expr#simplify.
    def simplify(expr, **params)
      expr.simplify(**params)
    end

    def version
      z3_version
    end
  end
end
