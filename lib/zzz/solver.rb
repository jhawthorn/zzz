module Zzz
  # Collects constraints and decides whether they can all hold at once.
  #
  #   s = Zzz::Solver.new(timeout: 1000)
  #   s.add(x > 0, x < 10)
  #   s.check  # => :sat
  #   s.model  # => #<Zzz::Model x=1>
  #
  # #check runs without the GVL, so other threads keep running during a long
  # solve, and Ctrl-C, Thread#raise, Thread#kill and Timeout.timeout all stop it.
  class Solver
    # +params+ are Z3 solver parameters (timeout: in milliseconds,
    # random_seed:, ...). +logic+ is an SMT-LIB logic like "QF_LIA", which can
    # pick a faster specialized solver.
    def self.new(context: Zzz.context, logic: nil, **params)
      solver = context._solver(logic&.to_s, params)
      solver.send(:initialize, params)
      solver
    end

    def initialize(params = {})
      @last_check = nil
      # Kept for #translate: Z3 doesn't copy them
      @params = params.dup
    end

    def inspect
      "#<#{self.class} #{assertions.size} assertions>"
    end

    def to_s = to_smt2

    # Adds constraints. Each must be a Bool expression.
    def add(*constraints)
      constraints.flatten.each { _add(Solver.constraint(context, _1)) }
      @last_check = nil
      self
    end
    alias_method :assert, :add

    def <<(constraint) = add(constraint)

    # Adds +constraint+ under the name +label+ (a Bool constant, or a name to
    # make one from). After an :unsat check, #unsat_core lists the labels of a
    # set of tracked constraints that can't hold together.
    def add_tracked(constraint, label)
      label = context.bool(label) unless label.is_a?(Expr)
      _add_tracked(Solver.constraint(context, constraint), label)
      @last_check = nil
      label
    end

    # :sat, :unsat or :unknown. +assumptions+ are Bool expressions that hold for
    # this check only.
    def check(*assumptions)
      @last_check = nil
      @last_check = _check(assumptions.flatten.map { Solver.constraint(context, _1) })
    end

    def sat?(*assumptions) = check(*assumptions) == :sat
    def unsat?(*assumptions) = check(*assumptions) == :unsat
    alias_method :satisfiable?, :sat?

    # The model found by the last check, which must have been :sat
    def model
      raise Error, "no model: the last check was #{@last_check.inspect}" unless @last_check == :sat
      _model
    end

    # Every model, as far as +vars+ go: after each one, rules out the values it
    # gave +vars+ and checks again. Returns an Enumerator without a block.
    #
    #   s.each_model(x, y).map { |m| [m[x], m[y]] }
    def each_model(*vars, limit: nil)
      vars = vars.flatten
      return enum_for(:each_model, *vars, limit: limit) unless block_given?
      raise ArgumentError, "each_model needs the expressions whose values differ between models" if vars.empty?
      scope do
        count = 0
        while (limit.nil? || count < limit) && check == :sat
          m = _model
          yield m
          count += 1
          add(context.or(vars.map { |v| v.ne(m.eval(v, completion: true)) }))
        end
      end
      self
    end

    # Saves the constraints so a later #pop can go back to them
    def push
      _push
      @last_check = nil
      self
    end

    def pop(n = 1)
      _pop(n)
      @last_check = nil
      self
    end

    # Pushes, yields, and pops whatever the block added
    def scope
      push
      begin
        yield self
      ensure
        pop
      end
    end

    def reset
      _reset
      @last_check = nil
      self
    end

    # Changes solver parameters; see Solver.new
    def set(**params)
      _set_params(params)
      @params.merge!(params)
      self
    end

    # A copy of this solver's assertions in +context+ (its scopes are
    # flattened: the copy has none to pop; before Z3 4.12.3 it can only be
    # made with none pushed).
    # Contexts can solve at the same time, so this is the way to check
    # several problems in parallel:
    #
    #   threads = problems.map do |solver|
    #     Thread.new { solver.translate(Zzz::Context.new).check }
    #   end
    def translate(context)
      if num_scopes > 0 && Gem::Version.new(Zzz.version) < Gem::Version.new("4.12.3")
        raise NotImplementedError, "Solver#translate with scopes pushed needs Z3 4.12.3 or newer (this is #{Zzz.z3_full_version})"
      end
      copy = _translate(context)
      copy.send(:initialize)
      copy.set(**@params)
    end

    # Reads SMT-LIB 2 assertions into this solver
    def from_smt2(str)
      _from_smt2(str)
      @last_check = nil
      self
    end

    def self.constraint(context, c)
      return c if c.is_a?(BoolExpr)
      case c
      when true, false
        raise TypeError, "expected a Bool expression, got #{c} (Zzz.true and Zzz.false are the constants)"
      when Expr
        raise TypeError, "expected a Bool expression, got #{c.sort}: #{c}"
      else
        raise TypeError, "expected a Bool expression, got #{c.class}"
      end
    end
  end
end
