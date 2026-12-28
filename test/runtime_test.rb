require_relative "test_helper"
require "timeout"

# The things a binding gets wrong that the z3 gem did: memory, the GVL,
# interrupts, threads, and core classes.
class RuntimeTest < ZzzTest
  def rss_mb
    File.read("/proc/self/status")[/VmRSS:\s+(\d+)/, 1].to_i / 1024
  end

  def test_expressions_are_freed
    skip "needs /proc" unless File.exist?("/proc/self/status")
    x = Zzz.int("x")
    churn = ->(base) { 100_000.times { |i| (x + (base + i)) * 3 > i } }
    churn.(0)
    GC.start
    before = rss_mb
    churn.(1_000_000)
    churn.(2_000_000)
    GC.start
    assert_operator rss_mb - before, :<, 50
  end

  # Ruby scans the stack conservatively, so a stale reference can keep a few of
  # these alive. A leak would keep all of them.
  def test_contexts_are_freed
    make = -> { c = Zzz::Context.new; s = c.solver; s.add(c.int("x") > 0); s.check; s.model }
    GC.start
    before = peak = Zzz::Context.live_count
    50.times do
      make.()
      peak = [peak, Zzz::Context.live_count].max
    end
    assert_operator peak, :>, before
    GC.start
    assert_operator Zzz::Context.live_count - before, :<, 10
  end

  # A context holds megabytes Ruby can't see, so the GC is told about them, and
  # collects dropped contexts without being asked
  def test_gc_collects_contexts_unprompted
    peak = 0
    500.times do
      Zzz::Context.new.int("x")
      peak = [peak, Zzz::Context.live_count].max
    end
    assert_operator peak, :<, 100
  end

  def test_check_releases_the_gvl
    ticks = 0
    ticker = Thread.new { loop { sleep 0.01; ticks += 1 } }
    s = Zzz::Solver.new(timeout: 500)
    s.add(unsolvable_problem)
    assert_equal :unknown, s.check
    assert_operator ticks, :>, 10
  ensure
    ticker&.kill
  end

  def test_timeout_interrupts_check
    s = Zzz::Solver.new
    s.add(unsolvable_problem)
    t = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    assert_raises(Timeout::Error) { Timeout.timeout(0.2) { s.check } }
    assert_operator Process.clock_gettime(Process::CLOCK_MONOTONIC) - t, :<, 2
    s.reset
    s.add(Zzz.int("x").eq(1))
    assert s.sat?
  end

  def test_thread_raise_interrupts_optimize
    o = Zzz::Optimize.new
    o.add(unsolvable_problem)
    o.minimize(Zzz.int("cube_x"))
    th = Thread.new { o.check }
    th.report_on_exception = false
    sleep 0.2
    th.raise(RuntimeError, "stop")
    assert_raises(RuntimeError) { th.join(5) }
  end

  def test_solver_interrupt_from_another_thread
    s = Zzz::Solver.new
    s.add(unsolvable_problem)
    th = Thread.new { s.check }
    sleep 0.2
    s.interrupt
    assert_equal :unknown, th.value
  end

  def test_sigint_raises_interrupt
    skip "needs fork" unless Process.respond_to?(:fork)
    r, w = IO.pipe
    pid = fork do
      r.close
      s = Zzz::Solver.new
      s.add(unsolvable_problem)
      w.puts "solving"
      w.flush
      begin
        s.check
        w.puts "returned"
      rescue Interrupt
        w.puts "interrupted"
      end
      exit!(0)
    end
    w.close
    assert_equal "solving\n", r.gets
    sleep 0.2
    Process.kill(:INT, pid)
    assert_equal "interrupted\n", Timeout.timeout(5) { r.gets }
  ensure
    Process.wait(pid) if pid
  end

  def test_threads_share_a_context
    results = 6.times.map do |t|
      Thread.new do
        Array.new(100) do |i|
          a, b = Zzz.int("a#{t}_#{i}"), Zzz.int("b#{t}_#{i}")
          GC.start if i % 25 == 0
          m = Zzz.solve((a * b).eq(391), a > 1, b > 1, a <= b)
          [m[a], m[b]]
        end.uniq
      end
    end.map(&:value)
    assert_equal [[[17, 23]]], results.uniq
  end

  def test_threads_wait_for_a_busy_context
    s = Zzz::Solver.new(timeout: 300)
    s.add(unsolvable_problem)
    th = Thread.new { s.check }
    sleep 0.05
    x = Zzz.int("waiter")
    assert_equal 1, Zzz.solve(x.eq(1))[x]
    assert_equal :unknown, th.value
  end

  CORE = [Integer, Float, Rational, Complex, String, Symbol, Array, Hash, TrueClass, FalseClass, NilClass, Object, Kernel, BasicObject]

  def test_core_classes_are_untouched
    lib = File.expand_path("../lib", __dir__) + "/"
    CORE.each do |klass|
      foreign = klass.ancestors.take_while { _1 != klass }
      assert_empty foreign, "#{klass} has modules prepended: #{foreign}"
      klass.instance_methods(false).each do |m|
        loc = klass.instance_method(m).source_location
        refute loc && loc[0].start_with?(lib), "#{klass}##{m} is defined by zzz at #{loc&.join(":")}"
      end
    end
  end
end
