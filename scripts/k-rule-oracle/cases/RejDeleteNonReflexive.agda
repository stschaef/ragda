-- With K on, the index equation `b =?= not b` is still not a Deletion: the
-- two sides are not definitionally equal, and `Solution` fails the occurs
-- check.  agda 2.9.0 is stuck and rejects.  A Deletion that skipped
-- `pureBlockOrEqualTerm` would accept this clause, and with it a match on a
-- `b == not b` that cannot exist.
module RejDeleteNonReflexive where

data Bool : Set where
  true false : Bool

not : Bool -> Bool
not true  = false
not false = true

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

k : (b : Bool) -> b == not b -> Bool
k b refl = true
