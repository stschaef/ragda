-- `Coverage.hs:906` is refused here, and this is the price, measured.
--
-- Under `--cubical-compatible`, `computeNeighborhoods` does not stop at the
-- constructors: for a fibrant higher-or-indexed family it appends one more
-- split branch from `computeHCompSplit`, which `cover` then fills in with
-- `Coverage/Cubical.hs`'s `createMissingHCompClause`.  The user never writes
-- that branch, so a covering is no harder to satisfy with the flag than
-- without; what changes is the *generated* clause, and this port generates
-- none of it.  `coverage::split::compute_neighbourhoods` therefore refuses the
-- families that reach it, fail-closed.
--
-- `agda` 2.9.0 exits 0 on this file.  This port exits 86, and the suite reports
-- OVER-REJECT.  That is the whole cost of the refusal, stated as a case rather
-- than as a sentence: **every split on an indexed family under
-- `--cubical-compatible` is refused.**
--
-- `AccIxSplitWithK.agda` is this file with `--with-K` and is accepted by both
-- binaries, which is what pins the cause to the flag rather than to the split.
{-# OPTIONS --cubical-compatible #-}
module AccIxSplitCC where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Fin : Nat → Set where
  fz : (n : Nat) → Fin (suc n)
  fs : (n : Nat) → Fin n → Fin (suc n)

pred : (n : Nat) → Fin n → Nat
pred .(suc n) (fz n)   = n
pred .(suc n) (fs n i) = n
