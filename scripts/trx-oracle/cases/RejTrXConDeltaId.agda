{-# OPTIONS --cubical #-}
-- Twin of AccTrXConDelta.
module RejTrXConDeltaId where
open import TrXBase

back : ∀ {ℓ ℓ'} {A : Set ℓ} (C : A → Set ℓ') {x y : A} → x ≡ y → (C y → Bool) → C x → Bool
back C refl f = f

test : back Flip (pathToEq loop) (λ b → b) true ≡ true
test = refl
