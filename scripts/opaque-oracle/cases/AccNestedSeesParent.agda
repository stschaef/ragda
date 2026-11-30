module AccNestedSeesParent where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- A nested block inherits its parent's unfolding set, which contains the
-- parent's own definitions.
opaque
  x : Nat
  x = 1

  opaque
    ok : x ≡ 1
    ok = refl
