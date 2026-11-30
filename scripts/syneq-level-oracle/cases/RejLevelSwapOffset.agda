-- The summands are swapped and, after canonicalising, differ in an offset.
module RejLevelSwapOffset where
open import Agda.Primitive
open import Agda.Builtin.Equality

L : Level → Level → Level
L a b = a ⊔ b

t : ∀ {ℓ} → Set (L ℓ (lsuc ℓ)) ≡ Set (L (lsuc (lsuc ℓ)) ℓ)
t = refl
