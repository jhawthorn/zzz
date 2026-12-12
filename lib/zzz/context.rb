module Zzz
  # Owns every Z3 object made in it. Objects from different contexts can't be
  # mixed. A context can be shared between threads: a thread that wants it while
  # another is solving waits for that solve to finish.
  class Context
    SORT_NAMES = %i[bool int real string].freeze

    def inspect
      "#<#{self.class}>"
    end

    # Constants

    def bool(name) = const(name, bool_sort)
    def int(name) = const(name, int_sort)
    def real(name) = const(name, real_sort)
    def string(name) = const(name, string_sort)
    def bitvec(name, size) = const(name, bitvec_sort(size))

    # Several constants at once, from separate names or one space-separated String:
    #
    #   x, y, z = Zzz.ints("x y z")
    def bools(*names) = split_names(names).map { bool(_1) }
    def ints(*names) = split_names(names).map { int(_1) }
    def reals(*names) = split_names(names).map { real(_1) }
    def strings(*names) = split_names(names).map { string(_1) }
    def bitvecs(*names, size) = split_names(names).map { bitvec(_1, size) }

    # A constant of the given sort whose name can't clash with any other
    def fresh(sort, prefix = "t")
      fresh_const(prefix.to_s, to_sort(sort))
    end

    alias_method :_const, :const
    private :_const

    # A constant of any sort. +sort+ is a Sort, or one of :bool, :int, :real
    # and :string.
    def const(name, sort)
      _const(name, to_sort(sort))
    end

    def array(name, domain, range)
      const(name, array_sort(to_sort(domain), to_sort(range)))
    end

    alias_method :_array_sort, :array_sort
    private :_array_sort

    def array_sort(domain, range)
      _array_sort(to_sort(domain), to_sort(range))
    end

    # An uninterpreted function. The last sort is what it returns:
    #
    #   f = Zzz.function("f", :int, :int, :bool) # f(Int, Int) -> Bool
    #   f[x, 1]
    def function(name, *sorts)
      raise ArgumentError, "a function needs at least a range sort" if sorts.empty?
      *domain, range = sorts.map { to_sort(_1) }
      _func_decl(name, domain, range)
    end

    # A sort whose values are the given names. Expressions of it compare with
    # the names as Symbols, and models give them back as Symbols.
    #
    #   color = Zzz.enum("Color", :red, :green, :blue)
    #   c = Zzz.const("c", color)
    #   solver.add(c.ne(:red))
    def enum(name, *values)
      values = values.flatten
      raise ArgumentError, "enum values must be unique" if values.map(&:to_s).uniq.size != values.size
      _enum_sort(name, values)
    end

    # A datatype: values built by constructors, each with fields. A field can
    # be of the datatype itself, which makes it recursive:
    #
    #   list = Zzz.datatype("List") do |l|
    #     l.constructor :empty
    #     l.constructor :cons, head: :int, tail: l
    #   end
    #   x = Zzz.const("x", list)
    #   Zzz.solve(x.cons?, x.head.eq(1), x.tail.eq(list.empty))
    def datatype(name, &block)
      datatypes(name) { |b| block.call(b) }.first
    end

    # Several datatypes that refer to each other. The block gets a builder for
    # each name:
    #
    #   tree, forest = Zzz.datatypes("Tree", "Forest") do |t, f|
    #     t.constructor :node, value: :int, children: f
    #     f.constructor :none
    #     f.constructor :more, first: t, rest: f
    #   end
    def datatypes(*names)
      raise ArgumentError, "datatypes needs a block" unless block_given?
      raise ArgumentError, "datatype names must be unique" if names.map(&:to_s).uniq.size != names.size
      builders = names.each_with_index.map { |n, i| DatatypeBuilder.new(n, i) }
      yield(*builders)
      _datatypes(builders.map(&:name), builders.map { _1.spec(self, builders) })
    end

    # A datatype with one constructor, named like the sort:
    #
    #   point = Zzz.record("Point", x: :int, y: :int)
    #   p = Zzz.const("p", point)
    #   Zzz.solve(p.eq(point[1, 2]))[p[:x]] # => 1
    def record(name, **fields)
      raise ArgumentError, "a record needs at least one field" if fields.empty?
      datatype(name) { |d| d.constructor(name, **fields) }
    end

    # Values

    # The literal for a Ruby value: true/false, an Integer, a Rational or Float
    # (as a Real), or a String
    def val(value)
      case value
      when Expr then value
      when true, false then bool_val(value)
      when Integer then int_val(value)
      when Rational, Float then real_val(value)
      when String then string_val(value)
      else raise TypeError, "can't convert #{value.class} into a Zzz::Expr"
      end
    end

    def int_val(n)
      _numeral(Integer(n).to_s, int_sort)
    end

    # Floats are read the way Ruby prints them, so 0.1 is 1/10, not the nearest double
    def real_val(r)
      r = r.rationalize if r.is_a?(Float) && r.finite?
      raise ArgumentError, "#{r} has no Real value" if r.is_a?(Float)
      r = Rational(r)
      _numeral("#{r.numerator}/#{r.denominator}", real_sort)
    end

    # Wraps around like the bit-vector does: bitvec_val(-1, 8) is #xff
    def bitvec_val(n, size)
      _numeral((Integer(n) % (1 << size)).to_s, bitvec_sort(size))
    end

    def true = bool_val(true)
    def false = bool_val(false)

    # An array whose every element is +value+
    def const_array(domain, value)
      Native.mk_const_array(to_sort(domain), val(value))
    end

    # Combinators. Each takes Exprs or Ruby values; Ruby values take the sort
    # of the expressions they appear with.

    def and(*args)
      args = bools_of(args.flatten)
      args.empty? ? self.true : Native.mk_and(args)
    end

    def or(*args)
      args = bools_of(args.flatten)
      args.empty? ? self.false : Native.mk_or(args)
    end

    def not(a) = Native.mk_not(bools_of([a])[0])
    def xor(a, b) = Native.mk_xor(*bools_of([a, b]))
    def implies(a, b) = Native.mk_implies(*bools_of([a, b]))

    # if-then-else: +a+ where +cond+ holds, otherwise +b+
    def ite(cond, a, b)
      cond = bools_of([cond])[0]
      a, b = unify(a, b)
      Native.mk_ite(cond, a, b)
    end

    # True when no two arguments are equal
    def distinct(*args)
      args = unify(*args.flatten)
      args.size < 2 ? self.true : Native.mk_distinct(args)
    end

    def sum(*args) = fold(args, :mk_add, :+, 0)
    def product(*args) = fold(args, :mk_mul, :*, 1)

    # Bit-vectors side by side, first argument most significant; or strings end to end
    def concat(*args)
      args = unify(*args.flatten)
      raise ArgumentError, "concat needs at least one argument" if args.empty?
      case args[0]
      when StringExpr, SeqExpr then args.size == 1 ? args[0] : Native.mk_seq_concat(args)
      when BitVecExpr then args.reduce { |a, b| Native.mk_concat(a, b) }
      else raise TypeError, "can't concat #{args[0].sort}"
      end
    end

    # Quantifiers. The body is the last argument, or what the block returns
    # (it's given the variables):
    #
    #   Zzz.forall(x) { x * x >= 0 }
    #   Zzz.forall(x, y, (x + y).eq(y + x))
    def forall(*vars, &block) = quantifier(:mk_forall_const, vars, block)
    def exists(*vars, &block) = quantifier(:mk_exists_const, vars, block)

    def solver(logic: nil, **params) = Solver.new(context: self, logic: logic, **params)
    def optimize(**params) = Optimize.new(context: self, **params)

    # A model of the constraints, or nil if there is none
    def solve(*constraints, **params)
      s = solver(**params)
      s.add(*constraints)
      s.sat? ? s.model : nil
    end

    # Accepts a Sort, or :bool, :int, :real or :string
    def to_sort(sort)
      case sort
      when Sort then sort
      when :bool then bool_sort
      when :int then int_sort
      when :real then real_sort
      when :string then string_sort
      else raise TypeError, "expected a Zzz::Sort or one of #{SORT_NAMES.map(&:inspect).join(", ")}, got #{sort.inspect}"
      end
    end

    # +value+ as an expression of +sort+. Expressions pass through unchanged.
    def cast(value, sort)
      return value if value.is_a?(Expr)
      case [sort.kind, value]
      in [:int, Integer] then int_val(value)
      in [:real, Integer | Rational | Float] then real_val(value)
      in [:bitvec, Integer] then bitvec_val(value, sort.size)
      in [:string, String] then string_val(value)
      in [:datatype, Symbol | String]
        c = sort.constructors.find { _1.arity == 0 && _1.name == value.to_s }
        raise TypeError, "#{sort} has no value #{value.inspect}" unless c
        c.call
      in [:datatype, Array | Hash] if sort.constructors.size == 1
        # A record's fields, by position or name
        value.is_a?(Hash) ? sort[**value.transform_keys(&:to_sym)] : sort[*value]
      else
        raise TypeError, "can't convert #{value.inspect} into #{sort}"
      end
    end

    # Converts every argument to an Expr of a single sort: Ruby values take the
    # sort of the expressions among them, and Ints meeting Reals become Reals.
    def unify(*args)
      exprs = args.grep(Expr)
      return args.map { val(_1) } if exprs.empty?
      if exprs.any?(ArithExpr) && args.any? { _1.is_a?(RealExpr) || _1.is_a?(Rational) || _1.is_a?(Float) }
        return args.map { |a| a.is_a?(IntExpr) ? a.to_real : cast(a, real_sort) }
      end
      args.map { _1.is_a?(Expr) ? _1 : exprs[0].cast(_1) }
    end

    private

    def fold(args, native, op, identity)
      args = unify(*args.flatten)
      return int_val(identity) if args.empty?
      return args[0] if args.size == 1
      args[0].is_a?(ArithExpr) ? Native.public_send(native, args) : args.reduce(op)
    end

    def split_names(names)
      names.flat_map { _1.is_a?(String) ? _1.split : [_1] }
    end

    def bools_of(args)
      args.map do |a|
        next a if a.is_a?(BoolExpr)
        raise TypeError, "expected a Bool expression, got #{a.sort}" if a.is_a?(Expr)
        raise TypeError, "expected a Bool expression, got #{a.inspect} (Zzz.true and Zzz.false are the constants)"
      end
    end

    def quantifier(native, vars, block)
      vars = vars.flatten
      body = block ? block.call(*vars) : vars.pop
      raise ArgumentError, "a quantifier needs at least one variable" if vars.empty?
      Native.public_send(native, vars, bools_of([body])[0])
    end
  end
end
