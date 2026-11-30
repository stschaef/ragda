module RejTermInstance where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
data ⊥ : Set where
record C : Set where
  field m : Nat → ⊥
open C {{...}}
f : Nat → ⊥
f n = m {{record { m = f }}} n
