-- Helper (not a row): the type of `f` mentions Nat under a renamed spelling,
-- and an importer runs pickName on it.
module HelperRenamed where
open import Agda.Builtin.Nat
import Agda.Builtin.Nat as N₁ renaming (Nat to Hombre)
f : N₁.Hombre → Nat
f x = x
