module RejTermAbstract where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
data ⊥ : Set where
abstract
  f : Nat → ⊥
  f n = f n
