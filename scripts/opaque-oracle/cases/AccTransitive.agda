module AccTransitive where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

opaque
  foo : Nat
  foo = 2

opaque
  unfolding foo
  bar : Nat
  bar = foo

-- `unfolding bar` brings in bar's whole unfolding set, foo included.
opaque
  unfolding bar
  ok : bar ≡ 2
  ok = refl
