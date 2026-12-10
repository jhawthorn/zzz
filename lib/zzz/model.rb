module Zzz
  # An assignment that satisfies the constraints a solver checked
  class Model
    include Enumerable

    def inspect
      pairs = to_h.map { |k, v| "#{k}=#{v.is_a?(Expr) ? v.to_s : v.inspect}" }
      "#<#{self.class} #{pairs.join(" ")}>"
    end

    # The value of +expr+ under this model, as a Ruby object where its sort has
    # one (see Expr#value) and as an Expr otherwise. +expr+ can be any
    # expression, or a constant's name. Constants the model leaves unconstrained
    # get a default value rather than nil.
    #
    #   model[x]       # => 7
    #   model[x + y]   # => 10
    #   model[:x]      # => 7
    def [](expr)
      e = eval(lookup(expr), completion: true)
      e.value? ? e.value : e
    end

    # +expr+ evaluated as an Expr. Without +completion+, constants the model
    # leaves unconstrained stay as they are.
    def eval(expr, completion: false)
      _eval(expr, completion)
    end

    # The constants the model assigns, as [name, value] pairs
    def each
      return enum_for(:each) { _consts.size } unless block_given?
      _consts.each do |decl, val|
        yield [decl.name.to_sym, (val.value? ? val.value : val)]
      end
      self
    end

    def size = _consts.size

    # The constants the model assigns, by name
    #
    #   model.to_h # => {x: 7, y: 3}
    def to_h(&block)
      block ? each.to_h(&block) : each.to_h
    end

    # The constants the model assigns, as {const => value Expr}
    def constants
      _consts.to_h { |decl, val| [decl.call, val] }
    end

    # Each uninterpreted function's interpretation, as
    # {FuncDecl => [{[arg values] => value}, else_value]} with everything as Exprs
    def functions
      _funcs.to_h do |decl, entries, els|
        [decl, [entries.to_h, els]]
      end
    end

    private

    def lookup(expr)
      return expr if expr.is_a?(Expr)
      name = expr.to_s
      decl, = _consts.find { |d, _| d.name == name }
      raise KeyError, "no constant named #{name} in the model" unless decl
      decl.call
    end
  end
end
