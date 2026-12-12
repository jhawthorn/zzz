module Zzz
  # A solver that also minimizes or maximizes objectives.
  #
  #   o = Zzz::Optimize.new
  #   o.add(x + y <= 10, x >= 0, y >= 0)
  #   o.maximize(3 * x + 2 * y)
  #   o.check   # => :sat
  #   o.model   # => #<Zzz::Model x=10 y=0>
  #
  # Like Solver#check, #check runs without the GVL and can be interrupted.
  class Optimize
    # An objective added with #minimize or #maximize. After a check, #value is
    # the optimum found.
    class Objective
      attr_reader :expr

      def initialize(optimize, index, expr, maximize)
        @optimize, @index, @expr, @maximize = optimize, index, expr, maximize
      end

      def maximize? = @maximize
      def minimize? = !@maximize

      # The bounds Z3 established, as Exprs; infinite ones mention "oo"
      def lower = @optimize.send(:_bound, @index, false)
      def upper = @optimize.send(:_bound, @index, true)

      # The optimum as a Ruby value, or nil if it's unbounded
      def value
        bound = @maximize ? upper : lower
        bound.value? ? bound.value : nil
      end

      def inspect
        "#<#{self.class} #{@maximize ? "maximize" : "minimize"} #{@expr}>"
      end
    end

    def self.new(context: Zzz.context, **params)
      opt = context._optimize(params)
      opt.send(:initialize, params)
      opt
    end

    def initialize(params = {})
      @last_check = nil
      @objectives = []
      # Kept for #translate: Z3 doesn't copy them
      @params = params.dup
    end

    attr_reader :objectives

    def inspect
      "#<#{self.class} #{assertions.size} assertions, #{@objectives.size} objectives>"
    end

    def to_s = to_smt2

    def add(*constraints)
      constraints.flatten.each { _add(Solver.constraint(context, _1)) }
      @last_check = nil
      self
    end
    alias_method :assert, :add

    def <<(constraint) = add(constraint)

    # A constraint that may be broken, at a cost of +weight+. Constraints with
    # the same +group+ are minimized together.
    def add_soft(constraint, weight = 1, group: "default")
      weight = weight.is_a?(Float) ? weight.rationalize : Rational(weight)
      raise ArgumentError, "weight must be positive" unless weight > 0
      _add_soft(Solver.constraint(context, constraint), weight.to_s, group.to_s)
      self
    end

    # Objectives are optimized in the order they're added, each one only
    # among the optima of those before it
    def minimize(expr) = objective(expr, false)
    def maximize(expr) = objective(expr, true)

    def check(*assumptions)
      @last_check = nil
      @last_check = _check(assumptions.flatten.map { Solver.constraint(context, _1) })
    end

    def sat?(*assumptions) = check(*assumptions) == :sat

    def model
      raise Error, "no model: the last check was #{@last_check.inspect}" unless @last_check == :sat
      _model
    end

    def push
      _push
      self
    end

    def pop
      _pop
      self
    end

    def scope
      push
      begin
        yield self
      ensure
        pop
      end
    end

    # A copy in +context+, without the Objective handles: objectives are read
    # through the copy's own #objectives (Z3 4.16 and newer)
    def translate(context)
      copy = _translate(context)
      copy.send(:initialize)
      copy.set(**@params)
    end

    def set(**params)
      _set_params(params)
      @params.merge!(params)
      self
    end

    private

    def objective(expr, maximize)
      raise TypeError, "can only optimize Int, Real or bit-vector expressions" unless expr.is_a?(ArithExpr) || expr.is_a?(BitVecExpr)
      obj = Objective.new(self, _objective(expr, maximize), expr, maximize)
      @objectives << obj
      obj
    end
  end
end
