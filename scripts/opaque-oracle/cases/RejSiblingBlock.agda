module RejSiblingBlock where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

opaque
  foo : Nat
  foo = 2

-- A second block without `unfolding foo` does not see foo's body.
opaque
  leak : foo ≡ 2
  leak = refl
