# zzz

Ruby bindings for the [Z3](https://github.com/Z3Prover/z3) SMT solver.

```ruby
require "zzz"

x, y = Zzz.ints("x y")
model = Zzz.solve(x + y == 10, x - y == 4)
model[x]    # => 7
model.to_h  # => {y: 3, x: 7}
```

## Install

zzz is a C extension, so it needs Z3's headers as well as the library
(Z3 4.13 or newer):

```sh
apt install libz3-dev   # or: brew install z3
gem install zzz
```

For a Z3 somewhere else, `gem install zzz -- --with-z3-dir=/path/to/z3`.

## Expressions

`Zzz.int`, `Zzz.real`, `Zzz.bool`, `Zzz.string` and `Zzz.bitvec(name, bits)`
make constants; the plural forms make several. Operators build expressions:

```ruby
x, y = Zzz.ints("x y")
p, q = Zzz.bools("p q")

x + 2 * y <= 10        # Ruby numbers work on either side
(p | q) & ~(p & q)     # & | ^ ~ (and !) for Bool; && and || can't be overloaded
p.implies(q)
Zzz.ite(x > 0, x, -x)  # if-then-else
Zzz.distinct(x, y)
Zzz.sum(x, y, 1)
Zzz.forall(x) { x * x >= 0 }
```

Ruby values take the sort of the expression they meet, and Ints meeting Reals
(or Rationals, or Floats) become Reals. `x == 1` is an expression; `1 == x`
is not: Ruby's `Integer#==` answers that itself, with `true`. Rather than
patch Integer, zzz has `Solver#add` refuse `true` and `false`, so the mistake
raises instead of passing silently.

Expressions print as SMT-LIB (`(+ x 1)`), and work as Hash keys (`eql?` and
`hash` compare structure). Since `==` builds an expression, which is always
truthy, `Array#include?`, `#index` and `#delete` can't find expressions; use
`any? { _1.eql?(x) }`, or a Hash or Set.

### Sorts

```ruby
b = Zzz.bitvec("b", 8)      # fixed width, wraps around
b[7..4]                     # extract bits
b >> 1                      # / % < >> are signed; udiv urem ult lshr unsigned

s = Zzz.string("s")
s + "!" == "hi!"
s.length; s.include?("h"); s.slice(0, 1)

a = Zzz.array("a", :int, :int)
a.store(1, 10)[1] == 10

color = Zzz.enum("Color", :red, :green, :blue)
c = Zzz.const("c", color)
c != :red                   # models give back Symbols

f = Zzz.function("f", :int, :int, :bool)   # f(Int, Int) -> Bool
f[x, 1]
```

### Regexes and counting

```ruby
digit = Zzz.re_range("0", "9")
number = Zzz.re("-").optional + digit.plus     # + | & - ~ star plus optional repeat
Zzz.solve(s.match?(number), s.length == 3)     # a 3-character number

a, b, c = Zzz.bools("a b c")
Zzz.at_most(a, b, c, 1)                        # also at_least, exactly
Zzz.pb_le({a => 3, b => 2, c => 2}, 4)         # weighted; also pb_ge, pb_eq
```

The regexes are Z3's, matching whole strings (not Ruby `Regexp`s).
`at_most` and friends are Z3 primitives, which isn't always faster than
adding up `ite(b, 1, 0)`: for a pigeonhole problem it was much slower.

### Datatypes

Records, unions of them, and recursive types. Constructors are methods on the
sort; fields and constructor tests are methods on its values:

```ruby
list = Zzz.datatype("List") do |l|
  l.constructor :empty
  l.constructor :cons, head: :int, tail: l   # the builder itself: a recursive field
end

l = Zzz.const("l", list)
m = Zzz.solve(l.cons?, l.head == 1, l.tail == list.cons(2, list.empty))
m[l]            # => #<Zzz::DatatypeExpr (cons 1 (cons 2 empty))>
m[l.tail.head]  # => 2

point = Zzz.record("Point", x: :int, y: :int)   # one constructor
pt = Zzz.const("pt", point)
pt == point[1, 2]
pt == {x: 1, y: 2}                              # or [1, 2]
```

A field named like a method expressions already have (`value`, `name`,
`sort`, ...) is read with `[]` instead: `pt[:name]`. `Zzz.datatypes` declares
several types that refer to each other, and models give datatype values back as
expressions (enum values are Symbols).

## Solving

```ruby
s = Zzz::Solver.new(timeout: 1000)  # params in milliseconds; logic: "QF_LIA" too
s.add(x > 0, x < 10)
s.check            # => :sat, :unsat or :unknown
s.model[x]         # => 1
s.model[x + 1]     # any expression, evaluated in the model

s.scope { s.add(x > 5); s.check }   # push, run, pop
s.check(x == 3)                     # assumptions, for this check only

s.each_model(x).map { |m| m[x] }.sort   # => [1, 2, ..., 9]

s.add_tracked(x > 20, "too_big")    # named, for #unsat_core
s.check                             # => :unsat
s.unsat_core                        # => [#<Zzz::BoolExpr too_big>]
```

`Zzz::Optimize` adds `minimize`, `maximize` and weighted `add_soft`:

```ruby
o = Zzz::Optimize.new
o.add(x + y <= 10, x >= 0, y >= 0)
profit = o.maximize(3 * x + 2 * y)
o.check
profit.value   # => 30
```

Models turn values into Ruby objects: Integer, Rational, true/false, String,
Symbol for enum values, and a Float for irrational reals (the model of
`r * r == 2`). Anything else stays an expression. `model.eval(expr)` always
returns the expression.

## Threads, interrupts and memory

`Solver#check` and `Optimize#check` release the GVL, so other threads run
during a long solve. Ctrl-C raises `Interrupt`, and `Timeout.timeout`,
`Thread#raise` and `Thread#kill` stop the solve too, all within milliseconds.
`Solver#interrupt` stops one from another thread, and `check` then returns
`:unknown`.

A context can be shared between threads, but only one of them can be solving in
it at a time: a thread that needs it waits for the solve to finish. To solve in
parallel, give each thread a context of its own and copy the problem into it
with `translate` (on expressions, solvers, models and, on Z3 5, optimizers):

```ruby
results = problems.map do |solver|
  Thread.new { solver.translate(Zzz::Context.new).check }
end.map(&:value)
```

Four copies of a pigeonhole problem took 2.69s one after another and 1.22s in
four threads, each copy in its own context. The module methods all exist on a context
(`ctx.int("x")`, `ctx.solver`, ...), and expressions from different contexts
can't be mixed without translating them.

Every Z3 object is reference counted and released when its Ruby object is
garbage collected, so expressions and contexts don't pile up in long-running
processes.

zzz doesn't patch any of Ruby's classes. Numbers on the left of `+` or `<` go
through `coerce`, which is why `1 == x` can't work.

## Errors

Z3's errors raise `Zzz::Error`, or its subclasses `Zzz::SortError` and
`Zzz::ParseError`, with Z3's message. Unknown or mistyped solver parameters
raise too, rather than being ignored.

## License

MIT
