-- A *record* definition that `--cubical-compatible` rejects and plain checking
-- accepts, and the twin of `AccRecordWithK.agda`.
--
-- The restriction is **not** `Rules/Record.hs:387` -- see `AccRecordCC.agda`
-- for why that site can reject nothing.  It is `Rules/Data.hs`'s `fitsIn`,
-- which `Rules/Record.hs:290` calls for the record constructor too:
--
--     whenM withoutKOption $ do
--       q <- viewTC eQuantityZeroHardCompile
--       applyPolarityToContext (withStandardLock UnusedPolarity) $
--         usableAtModality' (Just s) ConstructorType (setQuantity q unitModality) (unEl conT)
--
-- `--cubical-compatible` implies `--without-K` (`impliedPragmaOptions`), so the
-- flag switches this on, and `agda` 2.9.0 answers
--
--   (@0 A : Set) (x : A) → R is not usable at the required modality @ω
--   [UnusableAtModality]
--
-- That is the whole record-side strictness of the flag: it arrives through the
-- `--without-K` half and through the constructor, never through the record's
-- composition kit.
--
-- **This pair is blind in this port today, and the suite says so out loud.**
-- Reaching `usableAtModality'` needs an erased binder, which needs
-- `--erasure`, which `agda-cli`'s option table gates at the type-check stage.
-- So this file exits 86 for the *option*, not for the restriction, and its twin
-- `AccRecordWithK.agda` -- which `agda` accepts -- exits 86 for the same reason
-- and is reported OVER-REJECT.  Read them as a pair: the `Rej` row here is
-- passing for the wrong reason, and the `Acc` row is the evidence of that.
{-# OPTIONS --cubical-compatible --erasure #-}
module RejRecordCC where

record R : Set₁ where
  constructor c
  field
    @0 A : Set
    x    : A
