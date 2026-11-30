-- ragda-error: ShouldBeEmpty
-- An absurd pattern at a non-empty proposition: splitLast's dummy Prop
-- target lets the split run, and it finds a constructor, so the type is
-- not empty.  The target must not turn that into a pass.
{-# OPTIONS --prop #-}
module RejPropAbsurdNonEmpty where

data Nat : Set where
  zero : Nat

data P : Prop where
  a : P

f : P → Nat
f ()
