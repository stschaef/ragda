{-# OPTIONS --cubical #-}
module RejHITNotPositive where
open import Agda.Builtin.Cubical.Path

-- A negative occurrence in a *path* constructor's argument: the positivity
-- checker now plans HITs instead of refusing them, so it has to see it.
data D : Set where
  c : D
  p : (D → D) → c ≡ c
