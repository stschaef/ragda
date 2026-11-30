module AccGeneralizeConstrainedMeta where
-- Issue5845: the type of `lam` mentions metas that constraints also mention.
-- canGeneralize's `isConstrained x = return False` (Generalize.hs:362) keeps
-- such a meta out of the inherited set; generalising it anyway let a
-- constraint instantiate it during generalisation, which is upstream's
-- __IMPOSSIBLE__ (and this port's refusal).

open import Agda.Builtin.Sigma

data Ctx : Set₁
Env : Ctx → Set

data Ctx where
  _∷_ : (Γ : Ctx) → (T : Env Γ → Set) → Ctx

Env (Γ ∷ T) = Σ (Env Γ) T

variable
  Γ : Ctx
  A T : Env _ → Set

data Tm : (Γ : Ctx) → (T : Env Γ → Set) → Set₁ where
  lam : Tm (Γ ∷ A) T
