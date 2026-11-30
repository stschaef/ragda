module RejPLWrongParams where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

record P (A : Set) (n : Nat) : Set where
  constructor mk
  field the : A
open P

get : (A : Set) (n : Nat) → P A n → A
get A n p = the p

-- A projection-like function applied at the wrong parameters: the
-- principal argument has type P Bool 2, not P Bool 3.
bad : (p : P Bool 2) → Bool
bad p = get Bool 3 p
