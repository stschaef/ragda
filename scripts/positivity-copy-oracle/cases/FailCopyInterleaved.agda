-- ragda-error: NotStrictlyPositive
-- Fail/Issue8696-interleaved's shape: the copy lands in an earlier
-- interleaved block; a later block is negative through it via G.
module FailCopyInterleaved where

data ⊥ : Set where

module M (A : Set) where
  data F (X : Set) : Set where
    neg : (X → A) → F X
    pos : X → F X

data Dummy : Set
module N = M ⊥
data Dummy where
  mkD : Dummy

G : Set → Set
data Bad : Set
G X = N.F X
data Bad where
  bad : G Bad → Bad
