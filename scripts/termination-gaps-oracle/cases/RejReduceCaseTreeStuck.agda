-- `tryReduceNonRecursiveClause` reduces with `g`'s **case tree**
-- (`appDefE_ … (defCompiled def)`), not by first-match over the clauses.
-- They differ here: `h b false _` with `b` neutral.  First-match finds the
-- first clause a definite `No` (`true` against `false`) and the second a
-- `Yes`, and would reduce the call to `0`, dropping the argument `f b n`.
-- The case tree splits on the *first* argument first (`nextSplit`: the
-- first clause's first constructor pattern), is stuck on `b`, and the call
-- stays — with `f b n` among its arguments, the loop `f → f`.  `agda`
-- reports `[TerminationIssue]` on `f`.
--
-- Must-fail: reduce by first-match over `funClauses` (the first port of
-- this function did) and this row goes WRONG-ACCEPT.
module RejReduceCaseTreeStuck where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

mutual
  f : Bool → Nat → Nat
  f b n = h b false (f b n)

  h : Bool → Bool → Nat → Nat
  h false true  n = 0
  h x     false n = 0
  h true  true  n = f true n
