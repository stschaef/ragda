{-# OPTIONS --cubical #-}
-- `transport C refl b = b` gets the generated clause for `transpX-_≡_ p φ refl`
-- (createMissingTrXConClause); along the loop the fibre is flipped.
module AccTrXConFlip where
open import TrXBase

transport : ∀ {ℓ ℓ'} {A : Set ℓ} (C : A → Set ℓ') {x y : A} → x ≡ y → C x → C y
transport C refl b = b

test : transport Flip (pathToEq loop) true ≡ false
test = refl
