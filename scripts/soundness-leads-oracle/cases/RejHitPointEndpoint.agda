{-# OPTIONS --cubical #-}
module RejHitPointEndpoint where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool
data S¹ : Set where
  base : S¹
  loop : base ≡ base
f : S¹ → Bool
f base = true
f (loop i) = true
pin : f (loop i0) ≡ false
pin = λ _ → false
