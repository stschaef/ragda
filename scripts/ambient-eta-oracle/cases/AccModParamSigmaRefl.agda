module AccModParamSigmaRefl where
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma

-- `p₁ ≟ p₂ : Σ A B` mentions only module parameters; upstream flattens them
-- into the problem (Rules/LHS.hs:726-737) and solves p₂ := p₁.
module _ {A : Set} {B : A → Set} {p₁ p₂ : Σ A B} where
  back : p₁ ≡ p₂ → fst p₁ ≡ fst p₂
  back refl = refl
