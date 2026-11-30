-- The neighbour of `AccReduceNonRecClause`'s `g`.  `k` is in `f`'s SCC (its
-- second clause calls `f`), so `tryReduceNonRecursiveClause` reduces the call
-- `k true (f n)` by `k`'s first, *non-recursive* clause.  That clause keeps
-- its argument: the reduct is `f n`, and that call is the loop.  `f n` really
-- does not terminate, and `absurd` is a closed inhabitant of the empty type.
--
-- Must-fail: extract nothing from the reduct (treat a successful reduction as
-- "the call disappeared", which is what the old comment on the then-unported
-- `tryReduceNonRecursiveClause` said it did) and this row goes WRONG-ACCEPT.
module RejReduceKeepsCall where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

data ⊥ : Set where

mutual
  f : Nat → ⊥
  f n = k true (f n)

  k : Bool → ⊥ → ⊥
  k true  x = x
  k false x = f 0

absurd : ⊥
absurd = f 0
