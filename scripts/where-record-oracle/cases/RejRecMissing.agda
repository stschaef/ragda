-- **The headline must-fail for the record half.**  A record expression that
-- omits a required (visible) field.
--
-- `agda` 2.9.0 does not report this at the expression: `insertMissingFields`
-- fills the hole with a `UnificationMeta` and the module is then rejected for
-- `UnsolvedMetaVariables` (exit 42).  Either way it is rejected, which is what
-- this suite asks.
--
-- This port cannot take upstream's route.  `rules/decl.rs`'s `check_solved`
-- classifies a leftover `OpenMeta` as a WARNING -- deliberately, because
-- without `defaultOpenLevelsToZero` the port leaks level metas out of
-- ordinary declarations -- so a placeholder here would be built, accepted, and
-- exit 0.  `rules::record::insert_missing_fields` therefore refuses a missing
-- visible field outright.  The two binaries agree on the verdict and differ
-- on the reason; the reason is recorded in that function's doc comment.
module RejRecMissing where

postulate A : Set
postulate a : A

record R : Set where
  field
    f : A
    g : A

r : R
r = record { f = a }
