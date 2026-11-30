{-# OPTIONS --guardedness #-}
module RejFlatNotStructural where
-- tag: TerminationIssue
-- Issue636: `♭ x` is not structurally smaller than `c x`, so `not-d` does
-- not terminate (and `bad : ⊥` would follow).

open import Agda.Builtin.Coinduction

data ⊥ : Set where

data D : Set where
  c : ∞ D → D

d : D
d = c (♯ d)

not-d : D → ⊥
not-d (c x) = not-d (♭ x)

bad : ⊥
bad = not-d d
