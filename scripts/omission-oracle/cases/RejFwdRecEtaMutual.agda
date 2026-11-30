module RejFwdRecEtaMutual where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data ⊥ : Set where
mutual
  record R : Set where
    field x : Nat
          y : S
  data S : Set where
    s : S
  f : (a b : S) → a ≡ b
  f a b = refl
