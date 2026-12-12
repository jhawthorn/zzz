require_relative "test_helper"

class OptimizeTest < ZzzTest
  def setup
    @x, @y = Zzz.ints("x y")
  end

  def test_maximize
    o = Zzz::Optimize.new
    o.add(@x + @y <= 10, @x >= 0, @y >= 0, @y >= 2)
    obj = o.maximize(3 * @x + 2 * @y)
    assert_equal :sat, o.check
    assert_equal [8, 2], [o.model[@x], o.model[@y]]
    assert_equal 28, obj.value
  end

  def test_minimize_real
    r = Zzz.real("r")
    o = Zzz::Optimize.new
    o.add(r >= Rational(1, 3))
    obj = o.minimize(r)
    assert o.sat?
    assert_equal Rational(1, 3), obj.value
  end

  def test_unbounded
    o = Zzz::Optimize.new
    o.add(@x >= 0)
    obj = o.maximize(@x)
    assert o.sat?
    assert_nil obj.value
  end

  def test_lexicographic_objectives
    o = Zzz::Optimize.new
    o.add((@x + @y).eq(10), @x >= 0, @y >= 0, @x <= 7)
    o.maximize(@x)
    o.minimize(@y)
    assert o.sat?
    assert_equal [7, 3], [o.model[@x], o.model[@y]]
  end

  def test_soft_constraints
    o = Zzz::Optimize.new
    o.add_soft(@x.eq(1), 1)
    o.add_soft(@x.eq(2), 5)
    o.add_soft(@x.eq(3), 2)
    assert o.sat?
    assert_equal 2, o.model[@x]
  end

  def test_scope
    o = Zzz::Optimize.new
    o.add(@x >= 0)
    o.scope { o.add(@x < 0); assert_equal :unsat, o.check }
    assert o.sat?
  end
end
