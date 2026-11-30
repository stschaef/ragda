module RejTermLet where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
data ⊥ : Set where
f : Nat → ⊥
f n = let g = f in g n
