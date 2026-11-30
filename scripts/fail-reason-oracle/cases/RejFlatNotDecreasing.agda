{-# OPTIONS --guardedness #-}
module RejFlatNotDecreasing where
-- tag: TerminationIssue
-- Issue636 without the corecursive `d`: only `not-d` is checked, and `♭ x`
-- is not structurally smaller than `c x` (♭ is a coinductive projection, so
-- termination does not drop it).  Accepting `not-d` gives `D → ⊥`.

open import Agda.Builtin.Coinduction

data ⊥ : Set where

data D : Set where
  c : ∞ D → D

not-d : D → ⊥
not-d (c x) = not-d (♭ x)
