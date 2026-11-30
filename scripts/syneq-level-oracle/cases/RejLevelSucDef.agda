-- Twin of AccLevelSucDef: `lsuc ℓ` is not `ℓ ⊔ ℓ`.  An application of the
-- LEVELSUC builtin against a level node: the canonical level view reads it
-- as `ℓ + 1`, and the offset is what tells the two apart.
module RejLevelSucDef where
open import Agda.Primitive
open import Agda.Builtin.Equality

postulate
  P : Level → Set

t : ∀ {ℓ} → P (lsuc ℓ) ≡ P (ℓ ⊔ ℓ)
t = refl

S : Level → Level
S = lsuc
{-# INLINE S #-}

u : ∀ {ℓ} → P (S ℓ) ≡ P (ℓ ⊔ ℓ)
u = refl
