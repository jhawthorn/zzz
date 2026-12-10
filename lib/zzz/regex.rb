module Zzz
  # A regular expression over strings, for StringExpr#match?. Built from
  # Context#re and friends and combined with operators:
  #
  #   digit = Zzz.re_range("0", "9")
  #   number = Zzz.re("-").optional + digit.plus
  #   s.match?(number)
  #
  # These are Z3's regexes, not Ruby's: they match a whole string, and there
  # are no anchors, captures or backreferences.
  class RegexExpr
    # One after the other
    def +(other) = Native.mk_re_concat([self, cast(other)])
    def |(other) = Native.mk_re_union([self, cast(other)])
    def &(other) = Native.mk_re_intersect([self, cast(other)])
    # Matched by this one but not +other+
    def -(other) = Native.mk_re_diff(self, cast(other))
    # Every string this doesn't match
    def ~ = Native.mk_re_complement(self)

    def star = Native.mk_re_star(self)
    def plus = Native.mk_re_plus(self)
    def optional = Native.mk_re_option(self)

    # +min+ to +max+ repetitions; +max+ nil for no limit
    def repeat(min, max = min)
      raise ArgumentError, "repeat range #{min}..#{max} is empty" if max && max < min
      if max == 0
        context.re("")
      elsif max.nil?
        Native.mk_re_loop(self, min, 0)
      elsif min == max
        Native.mk_re_power(self, min)
      else
        Native.mk_re_loop(self, min, max)
      end
    end

    # Strings stand for themselves
    def cast(value)
      case value
      when RegexExpr then value
      when String, StringExpr then context.re(value)
      else raise TypeError, "can't convert #{value.inspect} into a regex"
      end
    end
  end

  class StringExpr
    # Whether the whole string matches +regex+ (a RegexExpr, or a String to
    # match literally)
    def match?(regex)
      regex = context.re(regex) unless regex.is_a?(RegexExpr)
      Native.mk_seq_in_re(self, regex)
    end
  end

  class Context
    # The regex matching exactly +string+ (a String or a StringExpr)
    def re(string)
      Native.mk_seq_to_re(string.is_a?(StringExpr) ? string : string_val(string))
    end

    # Any single character from +lo+ to +hi+ inclusive
    def re_range(lo, hi)
      [lo, hi].each do |c|
        raise ArgumentError, "re_range takes single characters, got #{c.inspect}" if c.is_a?(String) && c.length != 1
      end
      Native.mk_re_range(cast(lo, string_sort), cast(hi, string_sort))
    end

    # Any single character
    def re_any = Native.mk_re_allchar(string_sort)
    # Every string
    def re_all = Native.mk_re_full(string_sort)
    # No string at all
    def re_empty = Native.mk_re_empty(string_sort)

    # True when at most +k+ of the Bools hold
    def at_most(*bools, k) = Native.mk_atmost(bools_of(bools.flatten), k)
    def at_least(*bools, k) = Native.mk_atleast(bools_of(bools.flatten), k)
    def exactly(*bools, k) = pb_eq(bools.flatten.to_h { [_1, 1] }, k)

    # Weighted versions: the sum of the weights of the Bools that hold, compared
    # with +k+. Weights and k are Integers.
    #
    #   Zzz.pb_le({a => 3, b => 2, c => 2}, 4)
    def pb_le(weights, k) = pseudo_boolean(:mk_pble, weights, k)
    def pb_ge(weights, k) = pseudo_boolean(:mk_pbge, weights, k)
    def pb_eq(weights, k) = pseudo_boolean(:mk_pbeq, weights, k)

    private

    def pseudo_boolean(native, weights, k)
      weights = weights.to_a
      raise ArgumentError, "needs at least one Bool" if weights.empty?
      Native.public_send(native, bools_of(weights.map(&:first)), weights.map { Integer(_2) }, Integer(k))
    end
  end
end
