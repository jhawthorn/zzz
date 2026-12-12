$LOAD_PATH.unshift File.expand_path("../lib", __dir__)
require "zzz"
require "minitest/autorun"
require "timeout"

class ZzzTest < Minitest::Test
  def solve(*constraints) = Zzz.solve(*constraints)

  # A problem Z3 can't finish: there are no positive cubes summing to a cube
  def unsolvable_problem
    x, y, z = Zzz.ints("cube_x cube_y cube_z")
    [x > 0, y > 0, z > 0, (x * x * x + y * y * y).eq(z * z * z)]
  end
end
