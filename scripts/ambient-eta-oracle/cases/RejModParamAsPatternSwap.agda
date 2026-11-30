module RejModParamAsPatternSwap where
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma

module _ {A : Set} {B : A → Set} {p₁@(a₁ , b₁) p₂@(a₂ , b₂) : Σ A B} {x : A} where
  back : p₁ ≡ p₂ → a₁ ≡ x
  back refl = refl
