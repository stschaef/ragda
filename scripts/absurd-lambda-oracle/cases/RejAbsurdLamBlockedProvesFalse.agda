module RejAbsurdLamBlockedProvesFalse where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

data ⊥ : Set where

-- The postponed emptiness check must still run once `B := Nat`.
g : {B : Set} → (B → ⊥) → B → ⊥
g k b = k b

bad : ⊥
bad = g (λ ()) zero
