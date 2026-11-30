module RejTermInstanceSearch where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
data ⊥ : Set where
record C : Set where
  field m : ⊥
open C {{...}}
instance
  i : C
  i .C.m = m
bad : ⊥
bad = m
