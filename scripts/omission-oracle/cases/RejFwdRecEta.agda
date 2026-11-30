module RejFwdRecEta where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data ⊥ : Set where
record R : Set
f : (a b : R) → a ≡ b
f a b = refl
record R where
  field x : Nat
