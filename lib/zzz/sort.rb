module Zzz
  # The type of an expression: Int, Bool, (_ BitVec 8), (Array Int Bool), ...
  class Sort
    def inspect
      "#<#{self.class} #{self}>"
    end

    # A constant of this sort
    def const(name) = context.const(name, self)

    # Bits in a bit-vector sort
    def size
      raise Error, "#{self} is not a bit-vector sort" unless kind == :bitvec
      _bv_size
    end

    # An array sort's index sort
    def domain
      raise Error, "#{self} is not an array sort" unless kind == :array
      _domain
    end

    # An array sort's element sort
    def range
      raise Error, "#{self} is not an array sort" unless kind == :array
      _range
    end

    # A datatype's constructors; for an enum, one per value
    def constructors
      raise Error, "#{self} is not a datatype sort" unless kind == :datatype
      _constructors
    end

    # An enum's values, as Symbols
    def values
      constructors.select { _1.arity == 0 }.map { _1.name.to_sym }
    end

    def datatype? = false
  end
end
