module RejTermOpaque where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
data ⊥ : Set where
opaque
  f : Nat → ⊥
  f n = f n
