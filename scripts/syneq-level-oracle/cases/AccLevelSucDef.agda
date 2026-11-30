-- `lsuc ℓ` as written (an application of the LEVELSUC builtin) against the
-- level node a solved level meta stands for: the same level.
module AccLevelSucDef where
open import Agda.Primitive
open import Agda.Builtin.Equality

L : Level → Level → Level
L a b = a ⊔ b

postulate
  F : ∀ {a} → Set a → Set
  G : ∀ {a} (A : Set a) → F A → Set

t : ∀ {ℓ} (A : Set (L (lsuc ℓ) ℓ)) (x : F {lsuc ℓ} A) → G {_} A x ≡ G {L ℓ (lsuc ℓ)} A x
t A x = refl
