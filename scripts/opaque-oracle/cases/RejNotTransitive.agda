module RejNotTransitive where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

opaque
  foo : Nat
  foo = 2

-- bar's block does NOT unfold foo ...
opaque
  bar : Nat
  bar = foo

-- ... so unfolding bar exposes `bar = foo` and stops there.
opaque
  unfolding bar
  leak : bar ≡ 2
  leak = refl
