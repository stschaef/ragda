-- A level built by substitution (`L a b = a ⊔ b` unfolded at `ℓ`, `lsuc ℓ`)
-- is not canonical; the two sides order the same summands differently.
module AccLevelSwap where
open import Agda.Primitive
open import Agda.Builtin.Equality

L : Level → Level → Level
L a b = a ⊔ b

t : ∀ {ℓ} → Set (L ℓ (lsuc ℓ)) ≡ Set (L (lsuc ℓ) ℓ)
t = refl

u : ∀ {ℓ} → (Set (L ℓ (lsuc ℓ)) → Set) ≡ (Set (L (lsuc ℓ) ℓ) → Set)
u = refl
