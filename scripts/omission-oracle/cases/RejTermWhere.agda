module RejTermWhere where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
data ⊥ : Set where
f : Nat → ⊥
f n = g
  where g : ⊥
        g = f n
