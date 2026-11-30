-- A function on a HIT (with coverage-generated hcomp/transp clauses) in a
-- mutual block with a data type that occurs strictly positively in it.
-- Refused (positivity "Incompleteness") before the DefP-clause skip.
{-# OPTIONS --cubical #-}
module AccHitClausePos where

open import Agda.Builtin.Cubical.Path

data ⊤ : Set where
  tt : ⊤

data S¹ : Set where
  base : S¹
  loop : base ≡ base

mutual
  data D : Set where
    leaf : D
    c    : F base → D

  F : S¹ → Set
  F base     = ⊤ → D
  F (loop i) = ⊤ → D

ex : D
ex = c (λ _ → leaf)
