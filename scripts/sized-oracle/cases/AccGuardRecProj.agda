{-# OPTIONS --guardedness #-}
module AccGuardRecProj where

-- The twin of RejGuardNonRecProj: tail is recursive, so tail inh = inh is
-- guarded.
record Stream (A : Set) : Set where
  coinductive
  field
    head : A
    tail : Stream A
open Stream

data D : Set where
  z : D

inh : Stream D
head inh = z
tail inh = inh
