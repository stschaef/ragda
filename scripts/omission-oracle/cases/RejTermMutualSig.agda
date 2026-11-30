module RejTermMutualSig where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
data ⊥ : Set where
f : Nat → ⊥
g : Nat → ⊥
f n = g n
g n = f n
