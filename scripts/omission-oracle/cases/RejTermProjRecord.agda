module RejTermProjRecord where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
data ⊥ : Set where
record R : Set where
  field run : Nat → ⊥
open R
f : Nat → ⊥
f n = run (record { run = f }) n
