{-# OPTIONS --cubical #-}
module RejLoopIsRefl where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

-- A path constructor is not its own boundary: `loop i` is neutral for a
-- variable `i`, so `loop` is not the constant path.
data S¹ : Set where
  base : S¹
  loop : base ≡ base

t : loop ≡ (λ _ → base)
t = λ _ → loop
