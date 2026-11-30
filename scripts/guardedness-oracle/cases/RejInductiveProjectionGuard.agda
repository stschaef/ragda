-- Issue #1209: **only recursive coinductive projections are eligible**.
--
-- `compareArgs` counts `projsCaller` and `projsCallee` through
-- `isCoinductiveProjection True`, not through `isProjP`.  `P` here is an
-- `inductive` record, so `snd` is a projection but not a coinductive one, the
-- count is `0 - 0 = 0`, the corner is `Le`, and `snd bad = bad` must be
-- refused.
--
-- Flip that filter off — count every projection pattern — and the corner
-- becomes `Decr 1`, `--guardedness` accepts, and `bad` is a circular
-- inhabitant of an inductive record, i.e. a non-terminating closed term.  This
-- is the only row in the suite that tests the filter, and the mistake it
-- catches is a one-token one.
--
-- `no-eta-equality` keeps the case about the termination checker: with eta,
-- `agda` refuses at `[UnguardedEtaRecord]` before termination runs, and the
-- row would be measuring the record machinery instead.
{-# OPTIONS --guardedness #-}
module RejInductiveProjectionGuard where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

record P : Set where
  inductive
  no-eta-equality
  field
    fst : Nat
    snd : P
open P

bad : P
fst bad = zero
snd bad = bad
