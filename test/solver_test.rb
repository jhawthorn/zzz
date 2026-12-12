require_relative "test_helper"

class SolverTest < ZzzTest
  def setup
    @x, @y = Zzz.ints("x y")
    @s = Zzz::Solver.new
  end

  def test_check_and_model
    @s.add((@x + @y).eq(10), (@x - @y).eq(4))
    assert_equal :sat, @s.check
    assert_equal({ x: 7, y: 3 }, @s.model.to_h.sort.to_h)
    @s << (@x > 100)
    assert_equal :unsat, @s.check
  end

  def test_model_needs_a_sat_check
    assert_raises(Zzz::Error) { @s.model }
    @s.add(@x > 0)
    @s.check
    @s.add(@x < 0)
    assert_raises(Zzz::Error) { @s.model }
  end

  def test_add_rejects_ruby_booleans
    assert_raises(TypeError) { @s.add(true) }
    assert_raises(TypeError) { @s.add(false) }
    assert_raises(TypeError) { @s.add(@x + 1) }
    assert_raises(TypeError) { @s.add(nil) }
    @s.add(Zzz.true)
    assert @s.sat?
  end

  def test_assumptions
    @s.add(@x > 0)
    assert_equal :unsat, @s.check(@x < 0)
    assert_equal :sat, @s.check
  end

  def test_unsat_core
    a = @s.add_tracked(@x > 10, "big")
    @s.add_tracked(@x < 5, "small")
    @s.add_tracked(@y.eq(1), "unrelated")
    assert @s.unsat?
    core = @s.unsat_core.map(&:to_s).sort
    assert_equal %w[big small], core
    assert_kind_of Zzz::BoolExpr, a
  end

  def test_push_pop_scope
    @s.add(@x > 0)
    @s.scope do
      @s.add(@x < 0)
      assert @s.unsat?
      assert_equal 1, @s.num_scopes
    end
    assert @s.sat?
    assert_equal 0, @s.num_scopes
    assert_raises(Zzz::Error) { @s.pop }
  end

  def test_each_model
    @s.add(@x >= 1, @x <= 3, @y.eq(@x * 2))
    assert_equal [[1, 2], [2, 4], [3, 6]], @s.each_model(@x).map { |m| [m[@x], m[@y]] }.sort
    assert_equal 2, @s.each_model(@x, limit: 2).count
    assert_equal 0, @s.num_scopes
    assert @s.sat?
  end

  def test_assertions_and_reset
    @s.add(@x > 0, @y > 0)
    assert_equal ["(> x 0)", "(> y 0)"], @s.assertions.map(&:to_s)
    @s.reset
    assert_empty @s.assertions
  end

  def test_params
    s = Zzz::Solver.new(timeout: 5000, random_seed: 3)
    s.add(@x > 0)
    assert s.sat?
    assert_raises(Zzz::Error) { Zzz::Solver.new(no_such_param: 1) }
    assert_raises(TypeError) { Zzz::Solver.new(timeout: nil) }
    assert_raises(RangeError) { Zzz::Solver.new(timeout: -1) }
    s.set(timeout: 10)
  end

  def test_logic
    s = Zzz::Solver.new(logic: "QF_LIA")
    s.add(@x > 0)
    assert s.sat?
    assert_raises(Zzz::Error) { Zzz::Solver.new(logic: "QF_NOT_A_LOGIC").add(@x > 0) }
  end

  def test_timeout_param_gives_unknown
    s = Zzz::Solver.new(timeout: 100)
    s.add(unsolvable_problem)
    assert_equal :unknown, s.check
    assert_equal "timeout", s.reason_unknown
  end

  def test_smt2_round_trip
    @s.add(@x > 3)
    other = Zzz::Solver.new.from_smt2(@s.to_smt2)
    other.add(@x < 5)
    assert_equal 4, other.sat? && other.model[@x]
    assert_raises(Zzz::ParseError) { Zzz::Solver.new.from_smt2("(assert (+ 1 true))") }
    assert_equal ["(> x 3)"], Zzz.parse_smt2("(declare-const x Int) (assert (> x 3))").map(&:to_s)
  end

  # Z3 4.13's parser leaves the previous error set, which would be raised again
  def test_errors_are_not_reported_twice
    assert_raises(Zzz::ParseError) { Zzz::Solver.new.from_smt2("(assert (+ 1 true))") }
    assert_equal ["(> x 3)"], Zzz.parse_smt2("(declare-const x Int) (assert (> x 3))").map(&:to_s)
    assert_raises(Zzz::Error) { Zzz.int("x").simplify(no_such_param: 1) }
    assert_equal ["(> x 3)"], Zzz.parse_smt2("(declare-const x Int) (assert (> x 3))").map(&:to_s)
  end

  def test_statistics
    @s.add(@x > 0)
    @s.check
    stats = @s.statistics
    assert_kind_of Hash, stats
    assert stats.values.all? { _1.is_a?(Numeric) }
  end

  def test_errors_leave_the_solver_usable
    5.times { assert_raises(Zzz::ParseError) { @s.from_smt2("(assert (+ 1 true))") } }
    @s.add(@x.eq(1))
    assert @s.sat?
  end
end
