module RejImportedCopyNoUnfolding where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import OX.B
opaque
  t : C.b ≡ true
  t = refl
