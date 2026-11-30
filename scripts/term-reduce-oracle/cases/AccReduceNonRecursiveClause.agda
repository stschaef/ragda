-- tryReduceNonRecursiveClause (Termination/TermCheck.hs:1109).  `drop`'s
-- first clause mentions no member of the block (its second calls `loop`,
-- which puts both in one SCC), so the call
-- `drop (loop n) zero` is reduced away through it -- to `zero` -- and the
-- `loop n` inside its discarded argument is no call at all.
module AccReduceNonRecursiveClause where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

mutual
  loop : Nat → Nat
  loop n = drop (loop n) zero

  drop : Nat → Nat → Nat
  drop x zero    = zero
  drop x (suc m) = loop m
