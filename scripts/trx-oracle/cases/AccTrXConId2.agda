{-# OPTIONS --cubical #-}
-- An equality whose sides are both indices: splitting `idrefl a` solves two
-- equations, so the left inverse composes two retracts (composeRetract).
module AccTrXConId2 where
open import TrXBase

data Id {ℓ} {A : Set ℓ} : A → A → Set ℓ where
  idrefl : (a : A) → Id a a

pathToId : ∀ {ℓ} {A : Set ℓ} {x y : A} → x ≡P y → Id x y
pathToId {x = x} p = transp (λ i → Id x (p i)) i0 (idrefl x)

transportId : ∀ {ℓ ℓ'} {A : Set ℓ} (C : A → Set ℓ') {x y : A} → Id x y → C x → C y
transportId C (idrefl a) b = b

test : transportId Flip (pathToId loop) true ≡ false
test = refl
