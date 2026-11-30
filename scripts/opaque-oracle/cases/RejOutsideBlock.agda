module RejOutsideBlock where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

opaque
  foo : Nat
  foo = 2

leak : foo ≡ 2
leak = refl
