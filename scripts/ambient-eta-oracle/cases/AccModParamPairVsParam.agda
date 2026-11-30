module AccModParamPairVsParam where
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma

module _ {A : Set} {B : A → Set} {p : Σ A B} where
  back : (a : A) (b : B a) → (a , b) ≡ p → a ≡ fst p
  back a b refl = refl
