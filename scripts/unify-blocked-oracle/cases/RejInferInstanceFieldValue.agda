module RejInferInstanceFieldValue where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record C : Set where
  field k : Nat

record P : Set where
  field
    v : Nat
    ⦃ i ⦄ : C

instance
  c5 : C
  c5 = record { k = 5 }

p : P
P.v p = 1

-- The inferred clause really computes to the instance found.
test : C.k (P.i p) ≡ 4
test = refl
