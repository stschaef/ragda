module RejCopyRecSingleton where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
module M (A : Set) where
  record R : Set where
    field x : A
module N = M Nat
open N
t : (a b : R) → a ≡ b
t a b = refl
