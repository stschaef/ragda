-- `Agda/Builtin/Cubical/Equiv.agda` in miniature: alias, then a module macro
-- naming a submodule through the alias.
module AccAliasModuleEquals where
import AsLib as L
module H = L.Inner
q : L.A
q = H.baz
