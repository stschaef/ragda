{-# OPTIONS --prop #-}
module RejPropConflict where

data TestProp : Prop where
  p₁ p₂ : TestProp

data _≡P_ {A : Prop} (x : A) : A → Set where
  refl : x ≡P x

f : {P : Prop} → p₁ ≡P p₂ → P
f ()
