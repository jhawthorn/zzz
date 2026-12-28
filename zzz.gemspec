require_relative "lib/zzz/version"

Gem::Specification.new do |s|
  s.name = "zzz"
  s.version = Zzz::VERSION
  s.summary = "Ruby bindings for the Z3 SMT solver"
  s.description = "Bindings for the Z3 theorem prover: build constraints out of Ruby expressions and solve them."
  s.authors = ["John Hawthorn"]
  s.email = "john@hawthorn.email"
  s.homepage = "https://github.com/jhawthorn/zzz"
  s.license = "MIT"
  s.files = Dir["lib/**/*.rb", "ext/**/*.{c,rb}", "README.md", "LICENSE"]
  s.extensions = ["ext/zzz/extconf.rb"]
  s.required_ruby_version = ">= 3.2"
  s.requirements = "Z3 4.8.12 or newer, with its headers"
end
