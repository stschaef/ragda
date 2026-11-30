{-# OPTIONS --cubical #-}
-- Twin of AccTrXConFlip: transport along the loop is not the identity
-- (a clause that dropped the outer transp would say it is).
module RejTrXConFlipId where
open import TrXBase

transport : ∀ {ℓ ℓ'} {A : Set ℓ} (C : A → Set ℓ') {x y : A} → x ≡ y → C x → C y
transport C refl b = b

test : transport Flip (pathToEq loop) true ≡ true
test = refl
