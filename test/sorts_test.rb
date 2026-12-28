require_relative "test_helper"

class SortsTest < ZzzTest
  def test_bitvec_arithmetic_wraps
    b = Zzz.bitvec("b", 8)
    m = solve(b.eq(250 + Zzz.bitvec_val(10, 8)))
    assert_equal 4, m[b]
    assert_equal 255, solve(b.eq(-1))[b]
  end

  def test_bitvec_signedness
    a, b = Zzz.bitvecs("a b", 8)
    m = solve(a.eq(0x80), b.eq(a >> 1))
    assert_equal 0xc0, m[b]
    m = solve(a.eq(0x80), b.eq(a.lshr(1)))
    assert_equal 0x40, m[b]
    assert_nil solve(a.eq(0x80), a > 0)
    assert solve(a.eq(0x80), a.ugt(0))
    v = solve(a.eq(0xff)).eval(a, completion: true)
    assert_equal(-1, v.signed_value)
  end

  def test_bitvec_extract_concat_extend
    a = Zzz.bitvec("a", 8)
    m = solve(a.eq(0xa5))
    assert_equal 0xa, m[a[7..4]]
    assert_equal 0xa, m[a[4..7]]
    assert_equal 1, m[a[0]]
    assert_equal 0xa5a5, m[a.concat(a)]
    assert_equal 16, a.zero_extend(8).size
    assert_equal 0xffa5, m[a.sign_extend(8)]
    assert_equal 165, m[a.to_int]
    assert_equal(-91, m[a.to_int(signed: true)])
  end

  def test_bitvec_coerce
    a = Zzz.bitvec("a", 8)
    assert_equal "(bvadd #x01 a)", (1 + a).to_s
  end

  def test_arrays
    a = Zzz.array("a", :int, :int)
    i = Zzz.int("i")
    s = Zzz::Solver.new
    s.add a.store(1, 10)[i].eq(10), i.ne(1)
    m = s.sat? && s.model
    assert_equal 10, m[a[m[i]]]
    c = Zzz.const_array(Zzz.int_sort, 7)
    assert_equal 7, solve(i.eq(c[123]))[i]
    assert_equal Zzz.int_sort, a.domain
  end

  def test_strings
    s, t = Zzz.strings("s t")
    m = solve((s + t).eq("hello"), s.length.eq(2))
    assert_equal ["he", "llo"], [m[s], m[t]]
    assert_equal "ll", solve(t.eq(Zzz.string_val("hello").slice(2, 2)))[t]
    assert solve(s.eq("abc"), s.include?("b"), s.start_with?("a"), s.end_with?("c"))
    assert_equal 42, solve(Zzz.int("n").eq(Zzz.string_val("42").to_int))[:n]
  end

  def test_unicode_strings_round_trip
    s = Zzz.string("s")
    assert_equal "héllo ☃", solve(s.eq("héllo ☃"))[s]
    assert_equal 7, solve(Zzz.int("len").eq(Zzz.string_val("héllo ☃").length))[:len]
  end

  def test_escape_like_strings_round_trip
    s = Zzz.string("s")
    ["", "a\\b", "\\", "\\u{41}", "nul\0", "\x7f\u0080ÿ", "😀 \\u{1f600}", "\\u{e9}é"].each do |str|
      assert_equal str, Zzz.string_val(str).value
      assert_equal str.length, solve(Zzz.int("len").eq(Zzz.string_val(str).length))[:len]
      assert_equal str, solve(s.eq(str))[s]
    end
  end

  def test_enums
    color = Zzz.enum("Color", :red, :green, :blue)
    assert_equal %i[red green blue], color.values
    c, d = Zzz.const("c", color), Zzz.const("d", color)
    m = solve(c.ne(:red), c.ne(:blue), d.eq(c))
    assert_equal :green, m[c]
    assert_equal :green, m[d]
    assert_raises(TypeError) { Zzz::Context.new.cast(:purple, color) }
  end

  def test_uninterpreted_sorts_and_functions
    s = Zzz.uninterpreted_sort("S")
    a, b = Zzz.const("a", s), Zzz.const("b", s)
    f = Zzz.function("f", s, s)
    m = solve(a.ne(b), f[a].eq(b), f[b].eq(a))
    refute_nil m
    assert_kind_of Zzz::Expr, m[a]
    assert_raises(ArgumentError) { f[a, b] }
  end

  def test_function_interpretations
    f = Zzz.function("f", :int, :int)
    m = solve(f[1].eq(5), f[2].eq(7))
    entries, = m.functions.values.first
    values = entries.to_h { |args, v| [args.map(&:value), v.value] }
    assert_equal 7, values.fetch([2], m[f[2]])
    assert_equal 5, m[f[1]]
  end

  def test_sort_inspection
    assert_equal :int, Zzz.int_sort.kind
    assert_equal :bitvec, Zzz.bitvec_sort(4).kind
    assert_equal 4, Zzz.bitvec_sort(4).size
    assert_equal :string, Zzz.string_sort.kind
    assert_equal Zzz.int_sort, Zzz.int("x").sort
    assert_raises(Zzz::Error) { Zzz.int_sort.size }
  end
end
