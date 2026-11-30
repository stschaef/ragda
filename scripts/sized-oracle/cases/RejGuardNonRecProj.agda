{-# OPTIONS --guardedness #-}
module RejGuardNonRecProj where

-- isCoinductiveProjection True (Termination/Monad.hs:459): only a
-- *recursive* coinductive projection guards.  head : A is not, so
-- head inh = cons inh is an unguarded call (agda: TerminationIssue).
record Stream (A : Set) : Set where
  coinductive
  field
    head : A
    tail : Stream A
open Stream

data D : Set where
  cons : Stream D → D

inh : Stream D
head inh = cons inh
tail inh = inh
