{-# OPTIONS --cubical-compatible #-}
-- tag: ConstructorDoesNotFitInData
-- Fail/LargeIndicesWithoutK: the type of the unascribed `x` is a meta whose
-- sort is solved only through assign's checkSolutionSort on a meta-to-meta
-- solution (Sort.hs:202, sortOf's MetaV arm).  Without that, fitsIn's
-- leqSort was postponed and the failure surfaced later as NotLeqSort.
module RejForcedIndexArgTooLarge where

data Singleton {a} {A : Set a} : A → Set where
  [_] : ∀ x → Singleton x
