module AccModParamSigmaSym where
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma

module _ {A : Set} {B : A → Set} {p₁ p₂ : Σ A B} where
  sym′ : p₁ ≡ p₂ → p₂ ≡ p₁
  sym′ refl = refl
