-- The neighbour of `AccSolvedMetaArgument`: the underscore is solved to
-- `suc n`, the *same* index, so `f (suc n) x` calls `f (suc n) (d (suc n))`
-- and `f 1 (d 1)` really loops.
--
-- Must-fail: answer a *solved* meta argument the way upstream answers an
-- unsolved one (`Order.decr True (patternDepth p)`, issue #1281's optimism)
-- instead of instantiating it, and `_` against `suc n` reads as a descent:
-- WRONG-ACCEPT.
module RejSolvedMetaArgument where

open import Agda.Builtin.Nat

data D : Nat → Set where
  d : (n : Nat) → D n

f : (n : Nat) → D n → Nat
f zero    x = 0
f (suc n) x = f _ (d (suc n))
