module Zzz
  # A function symbol: what Zzz.function returns, and the head of every
  # application (Expr#decl).
  class FuncDecl
    def inspect
      "#<#{self.class} #{self}>"
    end

    # The function applied to +args+, which are cast to its domain
    #
    #   f = Zzz.function("f", :int, :bool)
    #   f[x + 1]
    def call(*args)
      dom = domain
      unless args.size == dom.size
        raise ArgumentError, "wrong number of arguments (given #{args.size}, expected #{dom.size})"
      end
      Native.mk_app(self, args.zip(dom).map { |a, s| context.cast(a, s) })
    end
    alias_method :[], :call

    def to_proc = method(:call).to_proc
  end
end
