module RejAbsurdLamBlockedNeverSolved where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

data ⊥ : Set where

-- `B` is never solved, so the absurd lambda is never checked.
u : {B : Set} → (B → ⊥) → Nat
u _ = 0

x : Nat
x = u (λ ())
