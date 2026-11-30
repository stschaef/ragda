-- `~/agda/test/Fail/Issue7751.agda`: `Def X' []` reduces through the
-- copy's `dataClause` to `Def M.X' [Apply Bad]`, and only the reduct has the
-- call `Bad → Bad`.  `agda` reports `[TerminationIssue]` at the `Bad` inside
-- the module application.  Before `tryReduceNonRecursiveClause` was ported
-- this was refused by `agda-cli`'s post-pass audit (exit 86) instead; it is
-- now refused by the termination checker itself, with `agda`'s error.
module RejReduceDataCopy where

module M (X : Set) where
  data X' : Set where

Bad : Set
open M Bad
Bad = X'
