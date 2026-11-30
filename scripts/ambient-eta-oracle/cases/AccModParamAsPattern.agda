module AccModParamAsPattern where
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma

-- stdlib Data.Product.Properties: as-patterns in the module telescope.
module _ {A : Set} {B : A → Set} {p₁@(a₁ , b₁) p₂@(a₂ , b₂) : Σ A B} where
  back : p₁ ≡ p₂ → a₁ ≡ a₂
  back refl = refl
