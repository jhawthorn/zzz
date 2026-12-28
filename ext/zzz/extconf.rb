require "mkmf"

# Z3's own pkg-config file, then Homebrew, then the usual places
pkg_config("z3")
if (brew = find_executable("brew"))
  prefix = `#{brew} --prefix z3 2>/dev/null`.strip
  dir_config("z3", "#{prefix}/include", "#{prefix}/lib") if !prefix.empty? && File.directory?(prefix)
end
_, libdir = dir_config("z3")

unless have_header("z3.h") && have_library("z3", "Z3_mk_context_rc", "z3.h")
  abort <<~MSG
    zzz needs Z3's headers and library. Install Z3 (apt install libz3-dev,
    brew install z3, ...) or point at it with
      gem install zzz -- --with-z3-dir=/path/to/z3
  MSG
end

# Newer than the oldest Z3 supported (4.8.12): zzz.c stands in for most of
# them, and raises NotImplementedError for the rest
%w[Z3_mk_re_diff Z3_mk_re_power Z3_mk_re_allchar Z3_mk_u32string
   Z3_get_string_contents Z3_optimize_translate].each { |f| have_func(f, "z3.h") }
have_const("Z3_CHAR_SORT", "z3.h")

# A Z3 outside the linker's search path still has to be found at runtime
if libdir && !libdir.empty?
  libdir.split(File::PATH_SEPARATOR).each { |d| $LDFLAGS << " -Wl,-rpath,#{d}" if File.directory?(d) }
end

$CFLAGS << " -std=c99 -Wall -Wno-unused-parameter"
create_makefile("zzz/zzz")
