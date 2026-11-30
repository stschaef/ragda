{-# OPTIONS --cubical #-}
-- Cubical.Data.Equality.S1's winding numbers, on Flip: composites of the
-- loop (`_∙_` matches `refl` too, so its trX-con clause runs first).  Only
-- forward transports: `notIsEquiv` is postulated, so the inverse is stuck.
module AccTrXWinding where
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

test2 : transport Flip (loop^ 2) true ≡ true
test2 = refl

test3 : transport Flip (loop^ 3) true ≡ false
test3 = refl

