# zzz

Ruby bindings for the [Z3](https://github.com/Z3Prover/z3) SMT solver.

## Installation

zzz needs Z3 4.8.12 or newer, with its headers:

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

Solving a sudoku:

```ruby
require "zzz"

puzzle = <<~GRID
  8 . . | . . . | . . .
  . . 3 | 6 . . | . . .
  . 7 . | . 9 . | 2 . .
  ------+-------+------
  . 5 . | . . 7 | . . .
  . . . | . 4 5 | 7 . .
  . . . | 1 . . | . 3 .
  ------+-------+------
  . . 1 | . . . | . 6 8
  . . 8 | 5 . . | . 1 .
  . 9 . | . . . | 4 . .
GRID

givens = puzzle.scan(/[.\d]/).each_slice(9).to_a
cells = Array.new(9) { |r| Array.new(9) { |c| Zzz.int("r#{r}c#{c}") } }

s = Zzz::Solver.new
cells.flatten.each { |cell| s.add(cell >= 1, cell <= 9) }
cells.each { |row| s.add(Zzz.distinct(row)) }
cells.transpose.each { |col| s.add(Zzz.distinct(col)) }
cells.each_slice(3) do |rows|
  rows.map { _1.each_slice(3).to_a }.transpose.each { |box| s.add(Zzz.distinct(box)) }
end
givens.flatten.zip(cells.flatten).each do |given, cell|
  s.add(cell.eq(given.to_i)) unless given == "."
end

s.check  # => :sat, in about 90ms
cells.each { |row| puts row.map { s.model[_1] }.join(" ") }
```

```
8 1 2 7 5 3 6 4 9
9 4 3 6 8 2 1 7 5
6 7 5 4 9 1 2 8 3
1 5 4 2 3 7 8 9 6
3 6 9 8 4 5 7 2 1
2 8 7 1 6 9 5 3 4
5 2 1 9 7 4 3 6 8
4 3 8 5 2 6 9 1 7
7 9 6 3 1 8 4 5 2
```

Equality is `eq` and `ne`. `==` only compares two expressions' structure,
and raises given anything else:

```ruby
x.eq(1)  # => #<Zzz::BoolExpr (= x 1)>
x == 1   # TypeError
```

## License

MIT
