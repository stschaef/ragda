-- stdlib Data.W (and 300+ modules behind it): a killArgs-pruned meta whose
-- permutation keeps binders after the GenRec and extra non-context
-- arguments is pruned in its whole creation context (pruneMeta,
-- Generalize.hs:614; getMetaContextArgs takeP).
module RejGenPrunePermGType where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma

record Container (s p : Level) : Set (lsuc (s ⊔ p)) where
  constructor _▷_
  field
    Shape    : Set s
    Position : Shape → Set p
open Container public

⟦_⟧ : ∀ {s p ℓ} → Container s p → Set ℓ → Set (s ⊔ p ⊔ ℓ)
⟦ S ▷ P ⟧ X = Σ S λ s → P s → X

private
  variable
    s p : Level
    C : Container s p

data W (C : Container s p) : Set (s ⊔ p) where
  sup : ⟦ C ⟧ (W C) → W C

sup-injective₁ : ∀ {s t : Shape C} {f : Position C s → W C} {g} →
                 sup (s , f) ≡ sup (t , g) → s ≡ t
sup-injective₁ refl = refl

head : W C → Shape C
head (sup (x , f)) = x

test : (C : Container lzero lzero) (s : Shape C) (f : Position C s → W C) →
       head (sup (s , f)) ≡ s
test C s f = refl

use : (C : Container lzero lzero) (s t : Shape C) (f : Position C s → W C)
      (g : Position C t → W C) → sup (s , f) ≡ sup (t , g) → s ≡ t
use C s t f g eq = sup-injective₁ {s = s} {t = t} {f = f} {g = f} eq
