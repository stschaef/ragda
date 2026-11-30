{-# OPTIONS --cubical #-}
-- Twin of AccTrXWinding: three loops flip.
module RejTrXWindingOff where
open import TrXBase

transport : ∀ {ℓ ℓ'} {A : Set ℓ} (C : A → Set ℓ') {x y : A} → x ≡ y → C x → C y
transport C refl b = b

_∙_ : ∀ {ℓ} {A : Set ℓ} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
refl ∙ q = q

loop' : base ≡ base
loop' = pathToEq loop

loop^ : Nat → base ≡ base
loop^ zero = refl
loop^ (suc n) = loop^ n ∙ loop'

test3 : transport Flip (loop^ 3) true ≡ true
test3 = refl
