module AccInlineOwnSpineResumed where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

data T : Set where
  leaf : T
  node : (Nat → T) → T

-- The INLINE function's *own* spine is postponed: after `comp size g` its
-- type `Sel (on s)` is blocked on the instance meta `s`
-- (postponeInstanceConstraints), so `5` waits (postponeArgs).  check_expr
-- has already returned the postponed meta, and only the resumed
-- continuation of checkArguments (Rules/Application.hs:440) sees
-- `comp size g 5`.  Without `unfoldInlined` there, `size` reaches the
-- termination checker unapplied.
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
size (node g) = comp size g 5
