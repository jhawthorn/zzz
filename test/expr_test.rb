require_relative "test_helper"

class ExprTest < ZzzTest
  def setup
    @x, @y = Zzz.ints("x y")
    @r = Zzz.real("r")
    @p, @q = Zzz.bools("p q")
  end

  def test_classes_follow_sorts
    assert_kind_of Zzz::IntExpr, @x
    assert_kind_of Zzz::RealExpr, @r
    assert_kind_of Zzz::BoolExpr, @p
    assert_kind_of Zzz::BoolExpr, @x < @y
    assert_kind_of Zzz::IntExpr, @x + 1
    assert_kind_of Zzz::BitVecExpr, Zzz.bitvec("b", 8)
    assert_kind_of Zzz::StringExpr, Zzz.string("s")
    assert_kind_of Zzz::ArrayExpr, Zzz.array("a", :int, :bool)
  end

  def test_to_s_is_smtlib
    assert_equal "(+ x 1)", (@x + 1).to_s
    assert_equal "(and p (not q))", (@p & !@q).to_s
    assert_equal "#<Zzz::IntExpr (+ x 1)>", (@x + 1).inspect
  end

  def test_numbers_on_either_side
    assert_equal "(+ 1 x)", (1 + @x).to_s
    assert_equal "(- 10 x)", (10 - @x).to_s
    assert_equal "(* 2 x)", (2 * @x).to_s
    assert_equal "(< 0 x)", (0 < @x).to_s
    assert_equal "(>= 5 x)", (5 >= @x).to_s
  end

  def test_bignums
    big = 2**100
    assert_equal big + 1, solve(@x.eq(big + 1))[@x]
    assert_equal(-big, solve((@x + big).eq(0))[@x])
  end

  def test_int_meets_real
    m = solve(@x.eq(2), @r.eq(@x / 4.0))
    assert_equal Rational(1, 2), m[@r]
    assert_kind_of Zzz::RealExpr, @x + Rational(1, 3)
    assert_kind_of Zzz::RealExpr, @x + @r
    assert_kind_of Zzz::RealExpr, 0.5 * @x
  end

  def test_float_literals_read_as_printed
    assert_equal Rational(1, 10), solve(@r.eq(0.1))[@r]
    assert_raises(ArgumentError) { @r + Float::NAN }
  end

  def test_integer_division_and_modulo
    m = solve(@x.eq(7 / Zzz.int_val(2)), @y.eq(Zzz.int_val(7) % 3))
    assert_equal [3, 1], [m[@x], m[@y]]
  end

  def test_power_and_abs
    assert_equal 8, solve(@x.eq(Zzz.int_val(2)**3))[@x]
    assert_equal 5, solve(@y.eq(-5), @x.eq(@y.abs))[@x]
  end

  def test_eq_builds_expressions
    assert_equal "(= x 1)", @x.eq(1).to_s
    assert_equal "(not (= x 1))", @x.ne(1).to_s
    assert_equal "(= p q)", @p.iff(Zzz.bool("q")).to_s
  end

  def test_eq_across_sorts_raises
    assert_raises(Zzz::SortError) { @x.eq(@p) }
    assert_raises(Zzz::SortError) { Zzz.bitvec("a", 8).eq(Zzz.bitvec("b", 16)) }
    assert_raises(TypeError) { @x.eq("one") }
  end

  def test_double_equals_compares_structure
    assert_equal true, @x + 1 == @x + 1
    assert_equal false, @x + 1 == @x + 2
    assert_equal true, @x + 1 != @x + 2
    assert_includes [@y, @x + 1], @x + 1
    assert_equal 1, [@y, @x + 1].index(@x + 1)
  end

  def test_double_equals_with_other_values_raises
    err = assert_raises(TypeError) { @x == 1 }
    assert_match(/use eq/, err.message)
    assert_raises(TypeError) { 1 == @x }
    assert_raises(TypeError) { @x != 1 }
    assert_raises(TypeError) { @x == nil }
  end

  def test_ruby_booleans_are_not_bool_expressions
    assert_raises(TypeError) { Zzz.and(true, @p) }
    assert_raises(TypeError) { @p & false }
    assert_raises(TypeError) { @p.implies(true) }
    assert_raises(TypeError) { Zzz.ite(true, 1, 2) }
    assert_raises(TypeError) { Zzz.not(false) }
    assert_raises(TypeError) { @p.eq(true) }
    assert_equal "(and p true)", Zzz.and(@p, Zzz.true).to_s
    assert_equal "(= p true)", @p.eq(Zzz.val(true)).to_s
  end

  def test_hash_keys_are_structural
    h = { @x + 1 => :a }
    assert_equal :a, h[@x + 1]
    assert_nil h[@x + 2]
    assert((@x + 1).eql?(@x + 1))
    refute((@x + 1).eql?(@x + 2))
    assert_equal [@x], [@x, Zzz.int("x")].uniq
  end

  def test_boolean_operators
    m = solve(@p ^ @q, @p.implies(@q))
    assert_equal [false, true], [m[@p], m[@q]]
    assert_nil solve(@p & ~@p)
    assert solve(@p | !@p)
    assert_equal "(= p q)", @p.iff(@q).to_s
  end

  def test_combinators
    assert_equal "true", Zzz.and.to_s
    assert_equal "false", Zzz.or.to_s
    assert_equal "(and p q)", Zzz.and(@p, @q).to_s
    assert_equal "(or p q)", Zzz.or([@p, @q]).to_s
    assert_equal "(distinct x y)", Zzz.distinct(@x, @y).to_s
    assert_equal "(+ x y 1)", Zzz.sum(@x, @y, 1).to_s
    assert_equal "(bvadd a a)", Zzz.sum(Zzz.bitvecs("a a", 4)).to_s
    assert_equal "0", Zzz.sum.to_s
    m = solve(Zzz.ite(@p, @x, 5).eq(5), @p, @x.ne(5))
    assert_nil m
    assert_equal 10, solve(@x.eq(Zzz.product(2, 5)))[@x]
  end

  def test_quantifiers
    s = Zzz::Solver.new
    s.add Zzz.forall(@y) { @y * @y >= 0 }
    assert s.sat?
    f = Zzz.function("f", :int, :int)
    s.add Zzz.forall(@y, f[@y].eq(@y + 1))
    s.add f[@x].eq(3)
    assert s.sat?
    assert_equal 2, s.model[@x]
    assert_raises(ArgumentError) { Zzz.forall(@x + 1) { @p } }
  end

  def test_substitute_and_simplify
    e = (@x + @y).substitute(@x => 1, @y => 2)
    assert_equal "3", e.simplify.to_s
    assert_equal 3, e.simplify.value
    assert_equal "(+ 3 x)", Zzz.simplify(@x + 1 + 2).to_s
  end

  def test_simplify_params_are_checked
    assert_raises(Zzz::Error) { (@x + 1).simplify(no_such_param: true) }
  end

  def test_value_requires_a_literal
    assert_raises(Zzz::Error) { (@x + 1).value }
    refute (@x + 1).value?
    assert Zzz.int_val(1).value?
  end

  def test_decl_and_args
    e = @x + @y
    assert_equal "+", e.decl.name
    assert_equal [@x, @y], e.args
    assert_equal "x", @x.name
  end

  def test_mixed_contexts_are_rejected
    other = Zzz::Context.new
    a = other.int("x")
    err = assert_raises(Zzz::Error) { Zzz::Native.mk_add([@x, a]) }
    assert_match(/different contexts/, err.message)
  end
end
