-- ragda-error: NotStrictlyPositive
-- The copy lands in an interleaved block that also holds the bad type.
module RejCopyInterleavedDirect where

data ⊥ : Set where

module M (A : Set) where
  data F (X : Set) : Set where
    neg : (X → A) → F X
    pos : X → F X

data Bad : Set
module N = M ⊥
data Bad where
  bad : N.F Bad → Bad
