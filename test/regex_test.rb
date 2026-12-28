require_relative "test_helper"

class RegexTest < ZzzTest
  def setup
    @s = Zzz.string("s")
    @digit = Zzz.re_range("0", "9")
  end

  def matches?(re, str) = Zzz.simplify(Zzz.string_val(str).match?(re)).value

  def test_building
    number = Zzz.re("-").optional + @digit.plus
    assert_kind_of Zzz::RegexExpr, number
    assert_equal '(re.++ (re.opt (str.to_re "-")) (re.+ (re.range "0" "9")))', number.to_s
  end

  def test_literal_and_operators
    assert matches?(Zzz.re("abc"), "abc")
    refute matches?(Zzz.re("abc"), "abcd")
    assert matches?(Zzz.re("a") | "b", "b")
    assert matches?((Zzz.re("a") | "b").star, "abba")
    assert matches?(Zzz.re("a").star, "")
    refute matches?(Zzz.re("a").plus, "")
    assert matches?(Zzz.re("a") + "b", "ab")
    assert matches?(~Zzz.re("a"), "b")
    refute matches?(~Zzz.re("a"), "a")
    assert matches?(Zzz.re_all & Zzz.re("x").star, "xx")
    refute matches?((Zzz.re("a") | "b") - Zzz.re("a"), "a")
    assert matches?(Zzz.re_any, "é")
    assert matches?(Zzz.re_any, "😀")
    refute matches?(Zzz.re_any, "ab")
    refute matches?(Zzz.re_any, "")
    refute matches?(Zzz.re_empty, "")
  end

  def test_repeat
    ab = Zzz.re("ab")
    assert matches?(ab.repeat(2), "abab")
    refute matches?(ab.repeat(2), "ab")
    assert matches?(ab.repeat(1, 3), "ababab")
    refute matches?(ab.repeat(1, 3), "abababab")
    assert matches?(ab.repeat(2, nil), "abababababab")
    refute matches?(ab.repeat(2, nil), "ab")
    assert matches?(ab.repeat(0, 0), "")
    refute matches?(ab.repeat(0, 0), "ab")
    assert_raises(ArgumentError) { ab.repeat(3, 1) }
  end

  def test_solving
    m = solve(@s.match?(Zzz.re("-").optional + @digit.plus), @s.length.eq(3), @s.start_with?("-"))
    assert_match(/\A-\d\d\z/, m[@s])
    assert_equal "ababab", solve(@s.match?(Zzz.re("ab").repeat(2, nil)), @s.length.eq(6))[@s]
    assert_nil solve(@s.match?(@digit.plus), @s.start_with?("x"))
    assert_nil solve(@s.match?(@digit.repeat(2)), @s.length.eq(3))
    assert_equal "hi", solve(@s.match?("hi"))[@s]
  end

  def test_range_takes_characters
    assert_raises(ArgumentError) { Zzz.re_range("ab", "z") }
    assert_raises(TypeError) { Zzz.re("a") | 1 }
  end

  def test_cardinality
    a, b, c, d = bs = Zzz.bools("a b c d")
    m = solve(Zzz.at_least(bs, 3), !a)
    assert_equal [false, true, true, true], bs.map { m[_1] }
    m = solve(Zzz.exactly(bs, 2), a, b)
    assert_equal [true, true, false, false], bs.map { m[_1] }
    assert_nil solve(Zzz.at_most(bs, 1), a, b)
    assert_nil solve(Zzz.at_most(a, b, c, d, 1), a, b)
    assert solve(Zzz.at_most(bs, 0), !a, !b, !c, !d)
  end

  def test_pseudo_boolean
    a, b, c = Zzz.bools("a b c")
    weights = { a => 3, b => 2, c => 2 }
    assert_nil solve(Zzz.pb_ge(weights, 6), !b)
    m = solve(Zzz.pb_eq(weights, 5), !c)
    assert_equal [true, true, false], [m[a], m[b], m[c]]
    assert_nil solve(Zzz.pb_le(weights, 4), a, b)
    assert solve(Zzz.pb_le([[a, 1], [b, 1]], 1), a)
    assert_raises(ArgumentError) { Zzz.pb_le({}, 1) }
    assert_raises(TypeError) { Zzz.at_most([Zzz.int("n")], 1) }
  end

  def test_optimizing_with_cardinality
    xs = Zzz.bools("o1 o2 o3 o4 o5")
    o = Zzz::Optimize.new
    o.add(Zzz.at_most(xs, 3))
    o.maximize(Zzz.sum(xs.map { Zzz.ite(_1, 1, 0) }))
    assert o.sat?
    assert_equal 3, xs.count { o.model[_1] }
  end
end
