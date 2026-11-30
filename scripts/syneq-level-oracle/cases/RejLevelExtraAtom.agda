-- One side has an atom the other lacks.
module RejLevelExtraAtom where
open import Agda.Primitive
open import Agda.Builtin.Equality

L : Level → Level → Level
L a b = a ⊔ b

t : ∀ {ℓ κ} → Set (L ℓ (lsuc ℓ)) ≡ Set (L (lsuc ℓ) κ)
t = refl
