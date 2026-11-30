module RejNPLAfter where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- NOT_PROJECTION_LIKE after a function makeProjection already made
-- projection-like (the manual's own example shape).  agda 2.9.0 resets
-- funProjection over the dropped clauses and then reduces `get 3 (mk true)`
-- to `3` ([UnequalTerms] 3 /= true).  ragda refuses the pragma.
record P (n : Nat) : Set where
  constructor mk
  field the-bool : Bool
open P

get : (n : Nat) (p : P n) → Bool
get _ p = p .the-bool
{-# NOT_PROJECTION_LIKE get #-}

test : get 3 (mk true) ≡ true
test = refl
