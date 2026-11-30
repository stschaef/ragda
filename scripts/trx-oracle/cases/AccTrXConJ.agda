{-# OPTIONS --cubical #-}
-- J with a motive over the path: the generated clause transports the
-- motive's value along `M (p i) (leftInv …)`.
module AccTrXConJ where
open import TrXBase

J : ∀ {ℓ ℓ'} {A : Set ℓ} {x : A} (M : (y : A) → x ≡ y → Set ℓ') → M x refl → {y : A} (p : x ≡ y) → M y p
J M m refl = m

test : J (λ y _ → Flip y) true (pathToEq loop) ≡ false
test = refl
