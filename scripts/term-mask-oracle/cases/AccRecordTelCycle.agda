-- A named, standing OVER-REJECT, and the only case in this suite that is
-- about `terSetTarget` rather than about the masks.
--
-- `termDef` skips a record unless the termination checker's *target* is a
-- record (`TermCheck.hs:491-494`), and upstream sets that target in
-- `termFunction` (`TermCheck.hs:391-400`), which it reaches through
-- `termMutual`'s `existsM allNames (usesCopatterns q or2M isRecord q)`
-- dispatch.
--
-- Here `R`'s field telescope calls `G` and `G`'s body calls `R`, so the edge
-- `termRecTel` supplies is exactly the one that would close the cycle.
--
-- **2026-09-12: the termination half of this row is closed, and the row is
-- still red.**  `termination::term_check::term_function` is `termFunction`
-- and `term_mutual` is the dispatch, so `termRecTel` now runs under
-- `TargetRecord`, the edge reaches the graph, and this file's `termMutual`
-- verdict is upstream's: `Terminates` for `G`, `TerminatesNot` for `R` —
-- which upstream discards, because "records need not terminate".
--
-- What refuses it now is one line in `agda-cli`'s post-pass audit
-- (`typecheck::audit`'s `termination_ran`), which asks a record for
-- `recTerminates == Some(true)` and gets `Some(false)`.  Relaxing that to
-- `is_some()` — which is what upstream's exemption actually means — was
-- tried and **reverted**: it takes `test/Fail`'s exit-0 row from 1 to 4.
-- `Issue121`, `Issue4447False` and `UnguardedEtaRecord` all start exiting 0,
-- none of them is a termination case (two `[NotStrictlyPositive]`, one
-- `[UnguardedEtaRecord]`), and `Issue4447False` ends in `Omega : ⊥`.  Every
-- signature contains a record — `Agda.Primitive`'s, through the prim library
-- — so that one line was the only thing making `acyclic` have the last word
-- on every file in the corpus.
--
-- So this row turns green when the positivity and eta gaps those three name
-- are closed, not before, and it is recorded here rather than in a scratchpad
-- so that the next agent does not re-derive it.
--
-- `agda` 2.9.0 accepts.  So this row is an over-rejection, which is the sound
-- direction.
--
-- `no-eta-equality` is load-bearing: with eta, `agda` rejects this at
-- `[UnguardedEtaRecord]` before the termination checker sees it, and the case
-- would be measuring the record machinery instead.
{-# OPTIONS --without-K #-}
module AccRecordTelCycle where

mutual
  record R : Set where
    inductive
    no-eta-equality
    field f : G

  G : Set
  G = R
