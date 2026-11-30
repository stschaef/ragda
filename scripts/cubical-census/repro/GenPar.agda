-- A generalisable variable (ℓ) used in a data type's parameter telescope.
-- agda 2.9.0: exit 0.  ragda 607487b6: exit 86, "a generalisable variable
-- used where nothing generalises it".  First-fire of 12 sampled cubical modules.
module GenPar where
open import Agda.Primitive

private
  variable
    ℓ : Level

data D {A : Set ℓ} (f : A → A) : Set ℓ where
  c : A → D f
