-- `RejRecordCC.agda` with `--cubical-compatible` replaced by `--with-K`.
--
-- `fitsIn`'s `usableAtModality'` is `whenM withoutKOption`, so with K enabled
-- the erased field is simply an erased field and `agda` 2.9.0 exits 0.
--
-- This port exits 86 on it, because `--erasure` is gated at the type-check
-- stage -- so the suite reports OVER-REJECT here, which is the standing record
-- that `RejRecordCC.agda`'s PASS is not evidence of anything.  Closing
-- `--erasure` is what makes this pair start measuring the restriction.
{-# OPTIONS --with-K --erasure #-}
module AccRecordWithK where

record R : Set₁ where
  constructor c
  field
    @0 A : Set
    x    : A
