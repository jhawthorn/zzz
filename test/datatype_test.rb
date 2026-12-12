require_relative "test_helper"

class DatatypeTest < ZzzTest
  def setup
    @list = Zzz.datatype("IntList") do |l|
      l.constructor :empty
      l.constructor :cons, head: :int, tail: l
    end
    @point = Zzz.record("Point", x: :int, y: :int)
  end

  def test_declaration
    assert_kind_of Zzz::DatatypeSort, @list
    assert_equal :datatype, @list.kind
    assert_equal %w[empty cons], @list.constructor_names
    assert_equal({ empty: [], cons: %i[head tail] }, @list.fields)
    refute @list.enum?
  end

  def test_construct_and_read
    l = @list.cons(1, @list.cons(2, @list.empty))
    assert_equal "(cons 1 (cons 2 empty))", l.to_s
    assert_equal l, l # identity, not an expression
    assert_equal 2, Zzz.simplify(l.tail.head).value
    assert_equal 1, Zzz.simplify(l[:head]).value
    assert_equal true, Zzz.simplify(l.cons?).value
    assert_equal false, Zzz.simplify(l.is?(:empty)).value
    assert_equal "(cons 3 empty)", @list.construct(:cons, head: 3, tail: @list.empty).to_s
  end

  def test_solving_with_recursive_values
    x = Zzz.const("x", @list)
    m = solve(x.cons?, x.head.eq(1), x.tail.cons?, x.tail.head.eq(2), x.tail.tail.eq(@list.empty))
    assert_equal "(cons 1 (cons 2 empty))", m[x].to_s
    assert_kind_of Zzz::DatatypeExpr, m[x]
    assert_equal 2, m[x.tail.head]
  end

  def test_records
    pt = Zzz.const("pt", @point)
    assert_equal "(Point 1 2)", @point[1, 2].to_s
    assert_equal "(Point 1 2)", @point[y: 2, x: 1].to_s
    assert_equal 2, solve(pt.eq([1, 2]))[pt.y]
    assert_equal 5, solve(pt.eq({ x: 5, y: 6 }))[pt[:x]]
    assert_raises(ArgumentError) { @point[1] }
    assert_raises(ArgumentError) { @point[x: 1] }
    assert_raises(ArgumentError) { @point[x: 1, y: 2, z: 3] }
    assert_raises(ArgumentError) { @list[1] }
  end

  def test_record_fields_of_any_sort
    r = Zzz.record("Mixed", flag: :bool, ratio: :real, name: :string, bits: Zzz.bitvec_sort(4), at: @point)
    v = Zzz.const("v", r)
    m = solve(v.flag, v.ratio.eq(Rational(1, 3)), v[:name].eq("hi"), v.bits.eq(15), v.at.x.eq(3))
    assert_equal [true, Rational(1, 3), "hi", 15, 3], [m[v.flag], m[v.ratio], m[v[:name]], m[v.bits], m[v.at.x]]
  end

  def test_mutual_recursion
    tree, forest = Zzz.datatypes("Tree", "Forest") do |t, f|
      t.constructor :node, value: :int, children: f
      f.constructor :none
      f.constructor :more, first: t, rest: f
    end
    t = Zzz.const("t", tree)
    m = solve(t[:value].eq(7), t.children.more?, t.children.first[:value].eq(8), t.children.rest.none?,
              t.children.first.children.none?)
    assert_equal "(node 7 (more (node 8 none) none))", m[t].to_s
    assert_equal forest, t.children.sort
  end

  def test_fields_shadowed_by_methods_are_reachable_with_brackets
    r = Zzz.record("Named", value: :int, sort: :int)
    v = Zzz.const("v", r)
    assert_raises(Zzz::Error) { v.value }
    assert_equal 4, solve(v[:value].eq(4))[v[:value]]
    assert_kind_of Zzz::Sort, v.sort
  end

  def test_method_missing_answers_only_known_names
    l = Zzz.const("l", @list)
    assert l.respond_to?(:head)
    assert l.respond_to?(:cons?)
    refute l.respond_to?(:nope)
    assert_raises(NoMethodError) { l.nope }
    assert_raises(NoMethodError) { @list.nope }
    assert_raises(ArgumentError) { l[:nope] }
    assert_raises(ArgumentError) { l.is?(:nope) }
  end

  def test_each_model_over_datatype_values
    v = Zzz.const("v", @list)
    s = Zzz::Solver.new
    s.add(v.cons?, v.tail.cons?, v.tail.tail.empty?, (v.head + v.tail.head).eq(10), v.head > v.tail.head, v.tail.head > 0)
    assert_equal [[6, 4], [7, 3], [8, 2], [9, 1]], s.each_model(v).map { |m| [m[v.head], m[v.tail.head]] }.sort
  end

  def test_declaration_errors
    err = assert_raises(Zzz::Error) { Zzz.datatype("Endless") { |d| d.constructor :more, rest: d } }
    assert_match(/well-founded/, err.message)
    assert_raises(ArgumentError) { Zzz.datatype("Nothing") { |d| } }
    assert_raises(ArgumentError) { Zzz.datatype("Twice") { |d| d.constructor :a; d.constructor :a } }
    assert_raises(ArgumentError) { Zzz.datatypes("A", "A") { |a, b| } }
    assert_raises(TypeError) { Zzz.record("BadField", x: :nope) }
  end

  def test_enums_are_still_symbols
    color = Zzz.enum("Shade", :light, :dark)
    assert_kind_of Zzz::DatatypeSort, color
    assert color.enum?
    c = Zzz.const("c", color)
    assert_equal :dark, solve(c.ne(:light))[c]
    assert_equal :light, solve(c.light?)[c]
  end

  def test_other_contexts
    ctx = Zzz::Context.new
    pair = ctx.record("Pair", a: :int, b: :int)
    v = ctx.const("v", pair)
    assert_equal 3, ctx.solve(v.eq([3, 4]))[v.a]
    assert_raises(Zzz::Error) { ctx.record("Mixed", p: @point) }
  end
end
