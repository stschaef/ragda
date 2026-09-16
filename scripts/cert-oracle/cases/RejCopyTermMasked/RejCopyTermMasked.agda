-- `RejCopyTerm`, plus the cover that launders it -- named for the same failure
-- mode as `RejBuiltinPrimTermMasked`: evidence that looks discharged but was
-- never computed.
--
-- The cycle is `Bad -> X' -> Bad` and it runs through the `dataClause` of the
-- datatype `open M Bad` copied.  Nothing in this build re-stamps a copied
-- `Defn::Datatype`'s clause -- `rec_check::mark_recursive` handles only a
-- `Defn::Function` -- and `term_check` never extracts calls from one either,
-- because `tryReduceNonRecursiveClause` is not ported.  So the only thing
-- standing between this file and exit 0 is that
-- `monad::signature::copy_def_` wrote `MaybeRecursive` rather than the literal
-- `NotRecursive` it used to write, and that `audit::termination_ran` reads it.
--
-- `double` is the cover, and it is *recursive* on purpose: it stops
-- `audit::acyclic` from being able to save the file, so a narrowing of the
-- copy gate that skips a copied datatype has nothing left to catch it.  `agda`
-- 2.9.0 rejects with `[TerminationIssue]`.
module RejCopyTermMasked where

module M (X : Set) where
  data X' : Set where

Bad : Set
open M Bad
Bad = X'

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

double : Nat → Nat
double zero    = zero
double (suc n) = suc (suc (double n))
