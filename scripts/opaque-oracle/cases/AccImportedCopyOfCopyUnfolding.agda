-- A copy of a copy, each made in a different imported module.
module AccImportedCopyOfCopyUnfolding where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import OX.D
opaque
  unfolding E.b
  t : E.b ≡ true
  t = refl
