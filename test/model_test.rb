require_relative "test_helper"

class ModelTest < ZzzTest
  def test_lookup_by_expr_name_and_expression
    x, y = Zzz.ints("x y")
    m = solve(x.eq(3), y.eq(4))
    assert_equal 3, m[x]
    assert_equal 3, m[:x]
    assert_equal 3, m["x"]
    assert_equal 7, m[x + y]
    assert_raises(KeyError) { m[:nope] }
  end

  def test_unconstrained_constants_get_a_value
    x, y = Zzz.ints("x y")
    m = solve(x.eq(1))
    assert_kind_of Integer, m[y]
    assert_kind_of Integer, m[x + y]
    assert_equal 1, m.eval(x).value
  end

  def test_enumerable
    x, p = Zzz.int("x"), Zzz.bool("p")
    m = solve(x.eq(5), p)
    assert_equal({ p: true, x: 5 }, m.to_h.sort.to_h)
    assert_equal 2, m.size
    assert_equal %i[p x], m.map(&:first).sort
    assert_match(/x=5/, m.inspect)
    assert_equal({ x => Zzz.int_val(5), p => Zzz.true }, m.constants)
  end

  def test_irrational_reals
    r = Zzz.real("r")
    m = solve((r * r).eq(2), r > 0)
    assert_in_delta Math.sqrt(2), m[r], 1e-12
  end
end
