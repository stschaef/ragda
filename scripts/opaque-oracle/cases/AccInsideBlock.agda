module AccInsideBlock where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

opaque
  foo : Nat
  foo = 2

  -- A block unfolds its own definitions.
  ok : foo ≡ 2
  ok = refl
