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
model = Zzz.solve((x + y).eq(10), (x - y).eq(4))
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

Equality is `eq` and `ne`. `==` only compares two expressions' structure,
and raises given anything else:

```ruby
x.eq(1)  # => #<Zzz::BoolExpr (= x 1)>
x == 1   # TypeError
```

## License

MIT
