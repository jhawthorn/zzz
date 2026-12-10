module Zzz
  # Declares a datatype's constructors. See Context#datatype.
  class DatatypeBuilder
    attr_reader :name, :constructors

    def initialize(name, index)
      @name = name.to_s
      @index = index
      @constructors = []
    end

    # A constructor and its fields, in order. A field's sort is a Sort, one of
    # :bool, :int, :real or :string, or a builder (this one or another being
    # declared alongside it) for a recursive field.
    def constructor(name, **fields)
      name = name.to_s
      raise ArgumentError, "constructor #{name} is already declared" if @constructors.any? { _1[0] == name }
      @constructors << [name, fields.map { |f, sort| [f.to_s, sort] }]
      self
    end

    def inspect = "#<#{self.class} #{@name}>"

    # The shape Context#_datatypes takes
    def spec(context, builders)
      raise ArgumentError, "datatype #{@name} has no constructors" if @constructors.empty?
      @constructors.map do |cname, fields|
        fields = fields.map do |fname, sort|
          ref = builders.index { _1.equal?(sort) }
          [fname, ref || context.to_sort(sort)]
        end
        [cname, "is-#{cname}", fields]
      end
    end
  end

  # A datatype's sort. Its constructors are methods on it:
  #
  #   list = Zzz.datatype("List") { |l| l.constructor :empty; l.constructor :cons, head: :int, tail: l }
  #   list.cons(1, list.empty)
  #
  # (or list.construct(:cons, 1, list.empty), for a constructor whose name a
  # Sort method already has). A record, one with a single constructor, can
  # also be built with [] from positional or keyword fields:
  #
  #   point = Zzz.record("Point", x: :int, y: :int)
  #   point[1, 2]
  #   point[x: 1, y: 2]
  class DatatypeSort
    def constructor_names = constructors.map(&:name)

    # The fields of each constructor, as names
    def fields
      constructors.each_with_index.to_h { |c, i| [c.name.to_sym, _accessors(i).map { _1.name.to_sym }] }
    end

    def enum?
      constructors.all? { _1.arity == 0 }
    end

    def construct(name, *args, **kwargs)
      i = constructor_index(name)
      c = constructors[i]
      unless kwargs.empty?
        raise ArgumentError, "give fields by position or by name, not both" unless args.empty?
        names = _accessors(i).map(&:name)
        unknown = kwargs.keys.map(&:to_s) - names
        raise ArgumentError, "#{c.name} has no field #{unknown.first}" unless unknown.empty?
        missing = names - kwargs.keys.map(&:to_s)
        raise ArgumentError, "missing field #{missing.first} for #{c.name}" unless missing.empty?
        args = names.map { |n| kwargs.fetch(n.to_sym) { kwargs[n] } }
      end
      c.call(*args)
    end

    # Builds the only constructor's value
    def [](*args, **kwargs)
      cs = constructors
      raise ArgumentError, "#{self} has #{cs.size} constructors; name one with construct" unless cs.size == 1
      construct(cs[0].name, *args, **kwargs)
    end

    def method_missing(name, *args, **kwargs, &block)
      return super unless constructor_names.include?(name.to_s)
      construct(name, *args, **kwargs)
    end

    def respond_to_missing?(name, include_private = false)
      constructor_names.include?(name.to_s) || super
    end

    # Index of the constructor called +name+
    def constructor_index(name)
      i = constructor_names.index(name.to_s)
      raise ArgumentError, "#{self} has no constructor #{name}" unless i
      i
    end
  end

  # A value of a datatype. Fields are read with [] (or a method of the same
  # name), and is? (or name?) tests which constructor made it:
  #
  #   l.is?(:cons)  # or l.cons?
  #   l[:head]      # or l.head
  #
  # Reading a field of the wrong constructor gives an unspecified value of the
  # field's sort, as in Z3: test with is? first.
  class DatatypeExpr
    def [](field)
      field = field.to_s
      s = sort
      s.constructors.each_index do |i|
        acc = s._accessors(i).find { _1.name == field }
        return acc.call(self) if acc
      end
      raise ArgumentError, "#{s} has no field #{field}"
    end

    def is?(constructor)
      s = sort
      s._recognizers[s.constructor_index(constructor)].call(self)
    end

    def method_missing(name, *args, &block)
      return super unless args.empty? && !block
      n = name.to_s
      s = sort
      if n.end_with?("?") && s.constructor_names.include?(n.chomp("?"))
        is?(n.chomp("?"))
      elsif s.fields.values.flatten.include?(n.to_sym)
        self[n]
      else
        super
      end
    end

    def respond_to_missing?(name, include_private = false)
      n = name.to_s
      s = sort
      (n.end_with?("?") && s.constructor_names.include?(n.chomp("?"))) ||
        s.fields.values.flatten.include?(n.to_sym) || super
    end
  end
end
