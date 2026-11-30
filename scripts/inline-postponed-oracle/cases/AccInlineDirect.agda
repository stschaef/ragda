module AccInlineDirect where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

data T : Set where
  leaf : T
  node : (Nat → T) → T

-- An under-applied INLINE function unfolds to a lambda (Match.hs:87), so
-- `comp size g` is `λ x → size (g x)` and the termination checker sees the
-- call `size (g x)`.
comp : {A B C : Set} → (B → C) → (A → B) → A → C
comp f g x = f (g x)
{-# INLINE comp #-}

-- K's argument type is blocked on an instance, as a `fromNat` literal's
-- is: the spine `K (comp size g)` is postponed (postponeArgs) and resumed
-- once the instance is found, and `unfoldInlined` must still run on the
-- resumed application (Rules/Application.hs:440).
record Sw : Set where
  field on : Bool
open Sw

Sel : Bool → Set
Sel true  = (Nat → Nat) → Nat
Sel false = Nat

instance
  sw : Sw
  sw = record { on = true }

postulate K : ⦃ i : Sw ⦄ → Sel (on i)

-- Not postponed: K's instance is given, so check_expr's own unfold applies.
size : T → Nat
size leaf     = 0
size (node g) = K ⦃ sw ⦄ (comp size g)
