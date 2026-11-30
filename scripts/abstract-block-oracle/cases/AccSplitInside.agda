module AccSplitInside where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

abstract
  data B : Set where
    x y : B

  f : B → Bool
  f x = true
  f y = false

  x′ : B
  x′ = x

  ok : f x′ ≡ true
  ok = refl
