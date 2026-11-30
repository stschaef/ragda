-- ragda-error: NotStrictlyPositive
-- D occurs only in the path constructor's clause of a function on a HIT (as
-- an argument of a postulate, hence Mixed); the point clause is ⊤.  The path
-- clause has no DefP pattern and must still be analysed alongside the
-- skipped hcomp/transp clauses.
{-# OPTIONS --cubical #-}
module RejHitPathClauseOnly where

open import Agda.Builtin.Cubical.Path

data ⊤ : Set where
  tt : ⊤

data S¹ : Set where
  base : S¹
  loop : base ≡ base

postulate
  K : Set → ⊤ ≡ ⊤

mutual
  data D : Set where
    c : F base → D

  F : S¹ → Set
  F base     = ⊤
  F (loop i) = K (D → D) i
