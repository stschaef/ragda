-- ragda-error: NotStrictlyPositive
-- A function on a HIT gets hcomp/transp clauses (DefP patterns) from the
-- coverage checker, which the occurrence analysis skips
-- (OccurrenceAnalysis.hs:584).  The user-written clauses are still analysed:
-- D occurs negatively in F's point clause.  The tail proves ⊥.
{-# OPTIONS --cubical #-}
module RejHitClauseNeg where

open import Agda.Builtin.Cubical.Path

data ⊥ : Set where

data S¹ : Set where
  base : S¹
  loop : base ≡ base

mutual
  data D : Set where
    c : F base → D

  F : S¹ → Set
  F base     = D → ⊥
  F (loop i) = D → ⊥

bad : D → ⊥
bad (c f) = f (c f)

boom : ⊥
boom = bad (c bad)
