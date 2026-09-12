-- Shared prelude for the `Cmd_load` oracle.  Kept in one file per case
-- (spliced by `scripts/interaction-oracle.sh`) because `agda-cli`'s
-- `certifiable` refuses a module with any import at all, so a two-file test
-- would measure that refusal instead of the protocol.
--
-- Nothing here needs a builtin or the primitive library: every `Acc` case must
-- be clean under *both* binaries, and reaching for `Agda.Builtin.*` would make
-- the suite measure the include path.

postulate
  A : Set
  B : Set
  a : A
  b : B
