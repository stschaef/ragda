module RejParentDoesNotSeeChild where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- The parent's unfolding set does not contain a nested block's definitions.
opaque
  opaque
    y : Nat
    y = 2

  leak : y ≡ 2
  leak = refl
