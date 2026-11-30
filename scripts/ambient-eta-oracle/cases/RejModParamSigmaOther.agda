module RejModParamSigmaOther where
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma

module _ {A : Set} {B : A → Set} {p₁ p₂ p₃ : Σ A B} where
  back : p₁ ≡ p₂ → fst p₁ ≡ fst p₃
  back refl = refl
