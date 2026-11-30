{-# OPTIONS --cubical #-}
-- AccTranspTwiceDelta, answered as if transported back along one loop.
module RejTranspTwiceDeltaOnce where
open import TrXBase

back : ∀ {ℓ ℓ'} {A : Set ℓ} (C : A → Set ℓ') {x y : A} → x ≡ y → (C y → Bool) → C x → Bool
back C refl f = f

twice : base ≡ base
twice = transp (λ i → base ≡ loop i) i0 (pathToEq loop)

test : back Flip twice (λ b → b) true ≡ false
test = refl
