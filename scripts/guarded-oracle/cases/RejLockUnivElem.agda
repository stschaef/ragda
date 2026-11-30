-- An element of a LockUniv type is not a type: Tick : primLockUniv, so
-- `t : Tick` cannot be used as the type of `x`.
module RejLockUnivElem where

primitive
  primLockUniv : Set₁

postulate
  Tick : primLockUniv
  t    : Tick
  x    : t
