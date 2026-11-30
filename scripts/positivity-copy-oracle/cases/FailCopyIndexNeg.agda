-- ragda-error: NotStrictlyPositive
-- D reaches the copied family's *index*.  An index occurs Mixed in its
-- family; the copy's pattern-less clause, un-expanded, says Unused.
module FailCopyIndexNeg where

data ⊤ : Set where
  tt : ⊤

module M (A : Set) where
  data Ix : Set → Set where
    ix : Ix A

mutual
  module N = M ⊤

  G : Set → Set
  G = N.Ix

  data D : Set where
    c : G D → D
