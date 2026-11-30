module AccUnfolding where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

opaque
  foo : Nat
  foo = 2

opaque
  unfolding foo

  ok : foo ≡ 2
  ok = refl
