-- Shared prelude for the termination-with-a-hole oracle.  Spliced onto each
-- `bodies/X.body` by `scripts/term-hole-oracle.sh`; kept in one file per case
-- because a two-file test would measure the import cone rather than the
-- termination checker.
--
-- Every case in this suite carries `--allow-unsolved-metas` in its own
-- `OPTIONS` pragma (in the body, so that the pragma is the first line of the
-- assembled file after the module header).  That is not a convenience: a file
-- with a `?` in it is exit 42 under `agda` 2.9.0 without the flag
-- (`[UnsolvedInteractionMetas]`), so an `Acc*` row could not exist at all
-- otherwise.  The flag is therefore the *only* way to reach the dangerous
-- state this suite is about — a module that this port accepts although it
-- still contains a live metavariable — and every `Rej*` row here has to stay
-- rejected with it on.

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Empty : Set where
