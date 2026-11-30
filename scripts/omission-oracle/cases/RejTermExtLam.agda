module RejTermExtLam where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
data ⊥ : Set where
f : Nat → ⊥
f = λ { zero → f zero ; (suc n) → f n }
