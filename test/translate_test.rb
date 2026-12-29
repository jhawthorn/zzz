require_relative "test_helper"

class TranslateTest < ZzzTest
  def setup
    @x, @y = Zzz.ints("x y")
    @other = Zzz::Context.new
  end

  def test_expressions_sorts_and_decls
    e = (@x + 2 * @y > 3).translate(@other)
    assert_equal "(> (+ x (* 2 y)) 3)", e.to_s
    assert_kind_of Zzz::BoolExpr, e
    assert_same @other, e.context
    assert_equal @other.int_sort, Zzz.int_sort.translate(@other)
    f = Zzz.function("tf", :int, :bool).translate(@other)
    assert_same @other, f.context
    assert_equal "tf", f.name
    assert @other.solve(e, @x.translate(@other).eq(0))
  end

  def test_same_context_is_a_no_op
    assert_same @x, @x.translate(Zzz.context)
  end

  def test_solver
    s = Zzz::Solver.new
    s.add(@x > 3, @y.eq(@x + 1), @x < 10)
    t = s.translate(@other)
    assert_same @other, t.context
    assert_equal ["(> x 3)", "(= y (+ x 1))", "(< x 10)"], t.assertions.map(&:to_s)
    assert t.sat?
    assert_equal t.model[:x] + 1, t.model[:y]
  end

  def test_solver_with_scopes
    s = Zzz::Solver.new
    s.add(@x > 3, @y.eq(@x + 1))
    s.push
    s.add(@x < 10)
    if Gem::Version.new(Zzz.version) < Gem::Version.new("4.12.3")
      assert_raises(NotImplementedError) { s.translate(@other) }
      return
    end
    t = s.translate(@other)
    assert_same @other, t.context
    assert_equal ["(> x 3)", "(= y (+ x 1))", "(< x 10)"], t.assertions.map(&:to_s)
    assert t.sat?
    assert_equal t.model[:x] + 1, t.model[:y]
    assert_equal 1, s.num_scopes
  end

  def test_translated_solver_is_still_interruptible
    t = Zzz::Solver.new.add(unsolvable_problem).translate(@other)
    assert_raises(Timeout::Error) { Timeout.timeout(0.2) { t.check } }
  end

  def test_model
    m = solve(@x.eq(5)).translate(@other)
    assert_same @other, m.context
    assert_equal 5, m[@x.translate(@other)]
    assert_equal({ x: 5 }, m.to_h)
  end

  def test_datatypes
    point = Zzz.record("TPoint", a: :int, b: :int)
    v = Zzz.const("tv", point)
    e = v.eq([1, 2]).translate(@other)
    m = @other.solve(e)
    assert_equal "(TPoint 1 2)", m[:tv].to_s
    assert_kind_of Zzz::DatatypeSort, point.translate(@other)
  end

  def test_optimize
    o = Zzz::Optimize.new
    o.add(@x <= 7)
    o.maximize(@x)
    if Gem::Version.new(Zzz.version) < Gem::Version.new("4.16")
      assert_raises(NotImplementedError) { o.translate(@other) }
    else
      t = o.translate(@other)
      assert t.sat?
      assert_equal 7, t.model[:x]
    end
  end

  def test_parallel_solving
    base = Zzz::Solver.new
    base.add(unsolvable_problem)
    base.set(timeout: 300)
    copies = Array.new(3) { base.translate(Zzz::Context.new) }
    now = -> { Process.clock_gettime(Process::CLOCK_MONOTONIC) }
    runs = copies.map { |s| Thread.new { [now.(), s.check, now.()] } }.map(&:value)
    starts, results, finishes = runs.transpose
    assert_equal [:unknown] * 3, results
    # If check held the GVL, a thread couldn't start until another had finished
    assert_operator starts.max, :<, finishes.min
  end
end
