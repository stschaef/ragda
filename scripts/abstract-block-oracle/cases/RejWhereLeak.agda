module RejWhereLeak where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

f : Bool
f = g
  where
  abstract
    g : Bool
    g = true

leak : f ≡ true
leak = refl
