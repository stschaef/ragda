{-# OPTIONS --allow-unsolved-metas --termination-depth=2 #-}
module RejMetaStillFails where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Empty : Set where

-- Even upstream's optimistic order for the hole (TermCheck.hs:1444) is only
-- `Le` against `x`, so the call does not descend: agda reports it.
f : Nat → Empty
f zero    = f zero
f (suc x) = f (suc ?)

absurd : Empty
absurd = f zero
