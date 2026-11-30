module RejOutsideValueRefl where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

abstract
  b : Bool
  b = true

leak : b ≡ true
leak = refl
