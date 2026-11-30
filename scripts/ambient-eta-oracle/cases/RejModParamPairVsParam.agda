module RejModParamPairVsParam where
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma

module _ {A : Set} {B : A → Set} {p q : Σ A B} where
  back : (a : A) (b : B a) → (a , b) ≡ p → a ≡ fst q
  back a b refl = refl
