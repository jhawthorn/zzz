module Zzz
  # A Z3 term. Operators build new terms rather than computing anything:
  # <tt>x + 1 > y</tt> is a BoolExpr to hand to a Solver.
  #
  # Ruby values combine with expressions and take their sort. Numbers can be on
  # either side of arithmetic and comparisons (<tt>1 + x</tt>, <tt>0 < x</tt>),
  # because Ruby asks the expression to #coerce them. Equality is the exception:
  # write <tt>x == 1</tt>, never <tt>1 == x</tt>, which Ruby's Integer#==
  # answers itself with plain +true+. Solver#add rejects true and false so that
  # mistake doesn't go unnoticed.
  #
  # Expressions work as Hash keys: #eql? and #hash compare structure.
  class Expr
    def inspect
      "#<#{self.class} #{self}>"
    end

    # An expression of this one's sort for +value+, or a TypeError
    def cast(value)
      value.is_a?(Expr) ? value : context.cast(value, sort)
    end

    def ==(other)
      a, b = begin
        context.unify(self, other)
      rescue TypeError
        # A Ruby value with no counterpart of this sort. Ruby's == must not raise:
        # Array#include? and friends call it with anything.
        return false
      end
      check_same_sort(a, b)
      Native.mk_eq(a, b)
    end

    def !=(other)
      result = (self == other)
      result.is_a?(Expr) ? Native.mk_not(result) : true
    end

    def ite(a, b) = context.ite(self, a, b)

    def simplify(**params) = Native.simplify(self, params)

    # Replaces each key of +map+ with its value
    #
    #   (x + y).substitute(x => 1) # => (+ 1 y)
    def substitute(map)
      from = map.keys
      to = map.map { |k, v| k.cast(v) }
      Native.substitute(self, from, to)
    end

    def name = decl&.name

    # Whether this is a value: a numeral, true or false, a string literal, an
    # enum value. Model#[] answers these as Ruby objects.
    def value?
      false
    end

    # The Ruby value of a literal: an Integer, Rational, true, false, String or
    # Symbol, depending on the sort. Raises if this isn't a literal.
    def value
      raise Error, "#{self} is not a value"
    end

    private

    def check_same_sort(a, b)
      sa, sb = a.sort, b.sort
      raise SortError, "can't compare #{sa} with #{sb}" unless sa == sb
    end
  end

  class BoolExpr
    def &(other) = context.and(self, other)
    def |(other) = context.or(self, other)
    def ^(other) = context.xor(self, other)
    def ~ = Native.mk_not(self)
    def ! = Native.mk_not(self)
    def implies(other) = context.implies(self, other)
    def iff(other) = self == other

    def value? = !_bool_value.nil?

    def value
      v = _bool_value
      raise Error, "#{self} is not a value" if v.nil?
      v
    end
  end

  class ArithExpr
    def +(other) = arith(:mk_add, other) { |a, b| [a, b] }
    def -(other) = arith(:mk_sub, other) { |a, b| [a, b] }
    def *(other) = arith(:mk_mul, other) { |a, b| [a, b] }

    def -@ = Native.mk_unary_minus(self)
    def +@ = self

    def **(other)
      a, b = context.unify(self, other)
      Native.mk_power(a, b)
    end

    def <(other) = compare(:mk_lt, other)
    def <=(other) = compare(:mk_le, other)
    def >(other) = compare(:mk_gt, other)
    def >=(other) = compare(:mk_ge, other)

    def abs = context.ite(self >= 0, self, -self)

    # Ruby asks for this when a number is on the left: <tt>1 + x</tt>
    def coerce(other)
      a, b = context.unify(other, self)
      [a, b]
    end

    private

    def arith(op, other)
      a, b = context.unify(self, other)
      Native.public_send(op, [a, b])
    end

    def compare(op, other)
      a, b = context.unify(self, other)
      Native.public_send(op, a, b)
    end
  end

  class IntExpr
    # Integer division. Z3 rounds like Ruby for positive divisors, but towards
    # positive infinity for negative ones (the remainder is never negative).
    def /(other)
      a, b = context.unify(self, other)
      Native.mk_div(a, b)
    end

    # The remainder of #/, which is never negative
    def %(other)
      a, b = context.unify(self, other)
      raise TypeError, "% needs Int operands" unless a.is_a?(IntExpr) && b.is_a?(IntExpr)
      Native.mk_mod(a, b)
    end

    def to_real = Native.mk_int2real(self)
    def to_int = self

    # A bit-vector of +size+ bits holding this value modulo 2**size
    def to_bitvec(size) = Native.mk_int2bv(size, self)

    # The decimal digits of this value, as a String expression
    def to_str_expr = Native.mk_int_to_str(self)

    def value? = numeral?

    def value
      s = _numeral_string
      raise Error, "#{self} is not a value" unless s
      Integer(s)
    end
  end

  class RealExpr
    def /(other)
      a, b = context.unify(self, other)
      Native.mk_div(a, b)
    end

    def to_real = self

    # The greatest integer not above this value
    def to_int = Native.mk_real2int(self)
    def int? = Native.mk_is_int(self)

    def value? = numeral? || algebraic?

    # A Rational, or for an irrational algebraic number (a model can have
    # those, like the square root of 2), a Float approximating it
    def value
      if algebraic?
        Float(_decimal_string(20).delete_suffix("?"))
      elsif (parts = _rational_parts)
        Rational(Integer(parts[0]), Integer(parts[1]))
      else
        raise Error, "#{self} is not a value"
      end
    end
  end

  # Fixed-width machine integers. Arithmetic wraps around. The operators that
  # care about sign (/, %, <, >>, ...) treat values as signed, as Z3's Python API
  # does; the u-prefixed methods are the unsigned versions.
  class BitVecExpr
    def size = sort.size

    def +(other) = bin(:mk_bvadd, other)
    def -(other) = bin(:mk_bvsub, other)
    def *(other) = bin(:mk_bvmul, other)
    def /(other) = bin(:mk_bvsdiv, other)
    # Signed remainder taking the divisor's sign, like Ruby's Integer#%
    def %(other) = bin(:mk_bvsmod, other)
    # Signed remainder taking the dividend's sign, like Integer#remainder
    def remainder(other) = bin(:mk_bvsrem, other)
    def udiv(other) = bin(:mk_bvudiv, other)
    def urem(other) = bin(:mk_bvurem, other)

    def &(other) = bin(:mk_bvand, other)
    def |(other) = bin(:mk_bvor, other)
    def ^(other) = bin(:mk_bvxor, other)
    def ~ = Native.mk_bvnot(self)
    def -@ = Native.mk_bvneg(self)
    def +@ = self

    def <<(other) = bin(:mk_bvshl, other)
    # Arithmetic (sign-extending) shift
    def >>(other) = bin(:mk_bvashr, other)
    # Logical (zero-filling) shift
    def lshr(other) = bin(:mk_bvlshr, other)

    def rotate_left(n) = n.is_a?(Integer) ? Native.mk_rotate_left(n, self) : bin(:mk_ext_rotate_left, n)
    def rotate_right(n) = n.is_a?(Integer) ? Native.mk_rotate_right(n, self) : bin(:mk_ext_rotate_right, n)

    def <(other) = bin(:mk_bvslt, other)
    def <=(other) = bin(:mk_bvsle, other)
    def >(other) = bin(:mk_bvsgt, other)
    def >=(other) = bin(:mk_bvsge, other)
    def ult(other) = bin(:mk_bvult, other)
    def ule(other) = bin(:mk_bvule, other)
    def ugt(other) = bin(:mk_bvugt, other)
    def uge(other) = bin(:mk_bvuge, other)

    # Bits +hi+ down to +lo+, inclusive. Also <tt>x[7..0]</tt>, or <tt>x[3]</tt>
    # for a single bit.
    def extract(hi, lo) = Native.mk_extract(hi, lo, self)

    def [](index)
      case index
      when Integer then extract(index, index)
      when Range
        hi, lo = index.begin, index.end
        hi, lo = lo, hi if hi < lo
        extract(hi, lo)
      else raise TypeError, "expected an Integer or a Range of bits"
      end
    end

    def zero_extend(bits) = Native.mk_zero_ext(bits, self)
    def sign_extend(bits) = Native.mk_sign_ext(bits, self)
    def concat(*others) = context.concat(self, *others)

    # The value as an Int, read as unsigned unless +signed+
    def to_int(signed: false) = Native.mk_bv2int(self, signed)

    def coerce(other)
      [cast(other), self]
    end

    def value? = numeral?

    # The bits as an unsigned Integer
    def value
      s = _numeral_string
      raise Error, "#{self} is not a value" unless s
      Integer(s)
    end

    # The bits as a two's complement Integer
    def signed_value
      v = value
      v >= (1 << (size - 1)) ? v - (1 << size) : v
    end

    private

    def bin(op, other)
      b = cast(other)
      Native.public_send(op, self, b)
    end
  end

  class ArrayExpr
    def domain = sort.domain
    def range = sort.range

    def [](index) = Native.mk_select(self, context.cast(index, domain))

    # A new array, equal to this one except at +index+
    def store(index, value) = Native.mk_store(self, context.cast(index, domain), context.cast(value, range))
  end

  class SeqExpr
    def length = Native.mk_seq_length(self)
    alias_method :size, :length

    def +(other) = context.concat(self, other)

    def include?(other) = Native.mk_seq_contains(self, cast(other))
    def start_with?(other) = Native.mk_seq_prefix(cast(other), self)
    def end_with?(other) = Native.mk_seq_suffix(cast(other), self)

    # The element (for a String, the one-character string) at +index+
    def at(index) = Native.mk_seq_at(self, int(index))

    # +length+ elements from +offset+; like String#[] with two arguments
    def slice(offset, length) = Native.mk_seq_extract(self, int(offset), int(length))

    def [](offset, length = nil)
      length ? slice(offset, length) : at(offset)
    end

    # The position of +other+ at or after +start+, or -1
    def index(other, start = 0) = Native.mk_seq_index(self, cast(other), int(start))

    # Replaces the first occurrence of +from+
    def sub(from, to) = Native.mk_seq_replace(self, cast(from), cast(to))

    private

    def int(v) = context.cast(v, context.int_sort)
  end

  class StringExpr
    def <(other) = Native.mk_str_lt(self, cast(other))
    def <=(other) = Native.mk_str_le(self, cast(other))
    def >(other) = Native.mk_str_lt(cast(other), self)
    def >=(other) = Native.mk_str_le(cast(other), self)

    # The Int a string of decimal digits spells, or -1 for any other string
    def to_int = Native.mk_str_to_int(self)

    def value? = !_string_value.nil?

    def value
      v = _string_value
      raise Error, "#{self} is not a value" if v.nil?
      v
    end
  end

  class DatatypeExpr
    # Only an enum's values have a Ruby counterpart (a Symbol); other datatype
    # values stay expressions, whose fields a model can evaluate
    def value?
      app? && decl.arity == 0 && sort.enum? && sort.constructors.include?(decl)
    end

    def value
      raise Error, "#{self} is not a value" unless value?
      decl.name.to_sym
    end
  end
end
