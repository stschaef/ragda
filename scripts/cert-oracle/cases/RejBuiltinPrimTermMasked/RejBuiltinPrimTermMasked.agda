-- `RejBuiltinPrimTerm`, plus the cover that used to launder it.
--
-- `three` is an ordinary non-recursive `Defn::Function`, so before
-- `PrimitiveData::terminates` existed the audit's `termination_ran` counted it
-- as `relevant`, found its `ClauseRecursive` verdict, and answered `Ran` over a
-- signature whose one interesting definition -- the reclassified, and
-- non-terminating, `_+_` -- that route had never looked at.  Now the
-- `Defn::Primitive` is counted too and has to present its own evidence.
--
-- `agda` 2.9.0 rejects this with `[TerminationIssue]`, and so must ragda.  The
-- rejection is over-determined on purpose: the real termination checker fires
-- at `_+_`'s definition, *before* the pragma reclassifies it, so this row also
-- stays red if the audit is removed entirely.  What it guards is the reverse
-- direction -- that a future short-cut through the audit cannot make a
-- reclassified non-terminating definition disappear behind an innocent
-- neighbour.
module RejBuiltinPrimTermMasked where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat
{-# BUILTIN NATURAL Nat #-}

_+_ : Nat → Nat → Nat
zero  + m = zero + m
suc n + m = suc (n + m)
{-# BUILTIN NATPLUS _+_ #-}

three : Nat
three = suc (suc (suc zero))
