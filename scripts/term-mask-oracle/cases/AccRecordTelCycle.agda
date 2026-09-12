-- A named, standing OVER-REJECT, and the only case in this suite that is
-- about `terSetTarget` rather than about the masks.
--
-- `termDef` skips a record unless the termination checker's *target* is a
-- record (`TermCheck.hs:491-494`), and upstream sets that target in
-- `termFunction` (`TermCheck.hs:391-400`), which it reaches through
-- `termMutual`'s `existsM allNames (usesCopatterns q or2M isRecord q)`
-- dispatch.  This port implements only `termMutual'`, the other arm, where the
-- target is `TargetOther` for the whole block — so the skip fires for *every*
-- record and `termRecTel`'s calls never reach the graph.  A missing call is
-- the direction that turns a non-terminating program into `Terminates`.
--
-- Here `R`'s field telescope calls `G` and `G`'s body calls `R`, so the missing
-- edge is exactly the one that would close the cycle.  `term_def` detects that
-- — it runs `term_rec_tel` as a probe, uses only whether the result is empty,
-- and throws the calls away because their matrix entries come from arithmetic
-- that has never been exercised — and `term_mutual` turns it into
-- `CannotDecide`, exit 86.
--
-- `agda` 2.9.0 accepts.  So this row is an over-rejection, which is the sound
-- direction, and it is the row that will turn green when `terSetTarget`,
-- `termFunction` and the dispatch are ported.  It is also the row that says
-- the refusal is *narrow*: it costs nothing on `~/agda/test` (the `Fail` and
-- `Succeed` exit histograms are byte-identical with and without it), because
-- in the common `mutual data E / record F` shape nothing calls `F`.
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
