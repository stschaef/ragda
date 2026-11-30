module RejTermProjLike where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
data ⊥ : Set where
record R : Set where
  field x : Nat
open R
pl : R → (Nat → ⊥) → Nat → ⊥
pl r k n = k n
f : Nat → ⊥
f n = pl (record { x = 0 }) f n
