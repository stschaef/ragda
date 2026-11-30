module RejFwdRecSingletonInDecl where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data ⊥ : Set where
record R : Set
data T : R → Set where
  t : (r : R) → T r
f : (a b : R) → T a → T b
f a b x = x
record R where
  field x : Nat
