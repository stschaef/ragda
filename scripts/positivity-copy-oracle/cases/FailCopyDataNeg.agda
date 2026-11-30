-- ragda-error: NotStrictlyPositive
-- Issue #8696 through a function: G = N.Neg is not unfolded while the
-- block is unconfirmed, so D's occurrence reaches the copy N.Neg only
-- through the occurrence graph, and the copy's own (eta-expanded) clause is
-- what says its argument is negative.  The installed agda accepts this.
module FailCopyDataNeg where

data ⊥ : Set where

module M (A : Set) where
  data Neg (X : Set) : Set where
    neg : (X → A) → Neg X

mutual
  module N = M ⊥

  G : Set → Set
  G = N.Neg

  data D : Set where
    lam : G D → D
