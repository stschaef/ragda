{-# OPTIONS --cubical #-}
-- AccTranspHCompFlip, answered as if the fibre were not flipped.
module RejTranspHCompFlipNone where
open import TrXBase

transport : ∀ {ℓ ℓ'} {A : Set ℓ} (C : A → Set ℓ') {x y : A} → x ≡ y → C x → C y
transport C refl b = b

hc : base ≡ base
hc = hcomp {φ = i0} (λ _ → isOneEmpty) refl

along : base ≡ base
along = transp (λ i → base ≡ loop i) i0 hc

test : transport Flip along true ≡ true
test = refl
