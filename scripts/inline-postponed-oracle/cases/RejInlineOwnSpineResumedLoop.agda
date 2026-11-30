module RejInlineOwnSpineResumedLoop where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

data T : Set where
  leaf : T
  node : (Nat → T) → T

-- AccInlineOwnSpineResumed's twin: the inlined body calls `size (node g)`,
-- the clause's own argument, so it loops and must be rejected.
record Sw : Set where
  field on : Bool
open Sw

instance
  sw : Sw
  sw = record { on = true }

Sel : Bool → Set
Sel true  = Nat → Nat
Sel false = Nat

mk : (b : Bool) → (Nat → Nat) → Sel b
mk true  h = h
mk false h = 0

comp : ⦃ s : Sw ⦄ → (T → Nat) → (Nat → T) → Sel (on s)
comp ⦃ s ⦄ f g = mk (on s) (λ x → f (g x))
{-# INLINE comp #-}

size : T → Nat
size leaf     = 0
size (node g) = comp size (λ _ → node g) 5
