{-# OPTIONS --cubical #-}
module RejHitPinWrongPoint where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool
data I2 : Set where
  l r : I2
  seg : l ≡ r
f : I2 → Bool
f l = true
f r = true
f (seg i) = true
pin : f (seg i1) ≡ f l
pin = λ _ → true
pin2 : f r ≡ false
pin2 = λ _ → false
