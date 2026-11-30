{-# OPTIONS --prop #-}
-- An equation between two constructors of a Prop-valued data type is not a
-- Conflict: the two are definitionally equal.  skipIrrelevantStrategy runs
-- first (Unify.hs:513) and skips it, so `db` builds `D a` and the clause for
-- it is missing.  A Conflict here would drop the reachable `db` case.
module RejPropIndexConflict where

data Bool : Set where
  true false : Bool

data P : Prop where
  a b : P

data D : P -> Set where
  da : D a
  db : D b

f : D a -> Bool
f da = true
