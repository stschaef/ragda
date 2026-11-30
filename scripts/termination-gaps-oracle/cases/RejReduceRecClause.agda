-- Only *non-recursive* clauses fire (`CompiledClause/Match.hs:79-84`, the
-- `couldBeRecursive mr && defTerminationUnconfirmed def` guard).  Here the
-- clause that `k true _` reaches is recursive (it calls `f`), so the call is
-- not reduced away; it stays in the graph, and with it the loop
-- `f → k → f` with no descent.  `f 0` does not terminate.
--
-- Read with `RejReduceKeepsCall`: there the clause that fires is
-- non-recursive and the loop is found *in the reduct*; here no clause fires.
module RejReduceRecClause where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

data ⊥ : Set where

mutual
  f : Nat → ⊥
  f n = k true n

  k : Bool → Nat → ⊥
  k true  n = f n
  k false n = f n

absurd : ⊥
absurd = f 0
