# zzz

Ruby bindings for the [Z3](https://github.com/Z3Prover/z3) SMT solver.

## Installation

zzz needs Z3 4.13 or newer, with its headers:

```sh
apt install libz3-dev   # or: brew install z3
gem install zzz
```

## Usage

```ruby
require "zzz"

x, y = Zzz.ints("x y")
model = Zzz.solve(x + y == 10, x - y == 4)
model[x]  # => 7
model[y]  # => 3
```

For more control, use a solver:

```ruby
s = Zzz::Solver.new
s.add(x > 0, x < 10)
s.check     # => :sat
s.model[x]  # => 1
```

zzz doesn't patch Integer or any other core class, so a number on the
left of `==` doesn't build an expression: `1 == x` calls `x == 1` but only
returns whether the result was truthy, which is `true`. Put the expression
first (`x == 1`), or make the number an expression with `Zzz.val`:

```ruby
Zzz.val(1) == x  # => #<Zzz::BoolExpr (= 1 x)>
```

## License

MIT
