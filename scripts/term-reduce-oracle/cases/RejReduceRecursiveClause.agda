-- AccReduceNonRecursiveClause's must-fail twin.  `drop (loop (suc n)) (suc n)`
-- matches `drop`'s SECOND clause, which is recursive (it calls `loop`), and a
-- clause that could be recursive is not used to reduce while the block's
-- termination is unconfirmed (CompiledClause/Match.hs:83).  So the call is
-- recorded as it stands, `loop (suc n)` is a non-decreasing call of `loop`,
-- and agda rejects the block.  Reducing through the recursive clause anyway
-- would turn the call into `loop n` -- a decrease -- and discard the
-- non-decreasing one, i.e. accept.
module RejReduceRecursiveClause where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

mutual
  loop : Nat → Nat
  loop zero    = zero
  loop (suc n) = drop (loop (suc n)) (suc n)

  drop : Nat → Nat → Nat
  drop x zero    = zero
  drop x (suc m) = loop m
