-- A postulate whose type is a function into a LockUniv type: agda 2.9.0
-- accepts it (the Pi's sort is left as funSort, not rejected).
module AccPiIntoLockUniv where

primitive
  primLockUniv : Set₁

postulate
  Tick : primLockUniv
  F    : Set → Tick
