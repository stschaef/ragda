{-# OPTIONS --cubical #-}
-- AccTranspTwiceFlip, answered as if the fibre were flipped once.
module RejTranspTwiceFlipOnce where
open import TrXBase

transport : ∀ {ℓ ℓ'} {A : Set ℓ} (C : A → Set ℓ') {x y : A} → x ≡ y → C x → C y
transport C refl b = b

twice : base ≡ base
twice = transp (λ i → base ≡ loop i) i0 (pathToEq loop)

test : transport Flip twice true ≡ false
test = refl
