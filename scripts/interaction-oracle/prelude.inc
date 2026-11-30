-- Shared prelude for the `Cmd_load` oracle.  Kept in one file per case
-- (spliced by `scripts/interaction-oracle.sh`) so that a case cannot pass or
-- fail for a reason living in another file.  This *used* to be forced rather
-- than chosen: `agda-cli`'s `certifiable` refused a module that had any import at
-- all.  It no longer does, and the cases that are about a cone rather than a
-- file are written out at the bottom of `interaction-oracle.sh`.
--
-- Nothing here needs a builtin or the primitive library: every `Acc` case must
-- be clean under *both* binaries, and reaching for `Agda.Builtin.*` would make
-- the suite measure the include path.

postulate
  A : Set
  B : Set
  a : A
  b : B
