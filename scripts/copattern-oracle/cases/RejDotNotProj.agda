-- The counterpart to the postfix-projection reading: `.(fst)` in an *argument*
-- position is a dot pattern, not a projection, even though `fst` is a field
-- name in scope (Agda issue #3130).  Parenthesising is how the user says so.
--
-- MUST FAIL for the *right* reason: `q` is not `zero`, so the dot pattern's
-- assertion is false and `checkDotPattern`'s `equalTerm` must refuse it.  If
-- the `.(...)` were read as a projection instead, the error would be about
-- elimination and the dot would never be checked.
module RejDotNotProj where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

record Pair : Set where
  no-eta-equality
  field
    fst : Nat
open Pair

data Sing : Nat → Set where
  mk : (n : Nat) → Sing n

bad : (n : Nat) → Sing n → Nat
bad .(zero) (mk n) = n
