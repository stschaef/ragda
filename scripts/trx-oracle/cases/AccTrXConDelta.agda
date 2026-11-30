{-# OPTIONS --cubical #-}
-- An argument after the path whose type depends on the split variable's
-- index: the generated clause transports it back along the left inverse
-- (covFillTele) before the recursive call.  It is a function on the fibre,
-- so going back along the loop applies `not` (forwards) to its argument.
module AccTrXConDelta where
open import TrXBase

back : ∀ {ℓ ℓ'} {A : Set ℓ} (C : A → Set ℓ') {x y : A} → x ≡ y → (C y → Bool) → C x → Bool
back C refl f = f

test : back Flip (pathToEq loop) (λ b → b) true ≡ false
test = refl
