{-# OPTIONS --cubical #-}
-- AccTranspTwiceFlip with an argument after the path whose type depends
-- on the index: transported back along both loops (the hcomp clause's
-- trFillTel, then trX-con's covFillTele), so the function sees `true`.
module AccTranspTwiceDelta where
open import TrXBase

back : ∀ {ℓ ℓ'} {A : Set ℓ} (C : A → Set ℓ') {x y : A} → x ≡ y → (C y → Bool) → C x → Bool
back C refl f = f

twice : base ≡ base
twice = transp (λ i → base ≡ loop i) i0 (pathToEq loop)

test : back Flip twice (λ b → b) true ≡ true
test = refl
