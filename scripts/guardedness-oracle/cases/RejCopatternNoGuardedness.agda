-- `AccCopatternGuarded`, one flag apart.  With `--no-guardedness` the only
-- evidence the definition has is in the (0,0) corner, which the criterion
-- ignores, so it must be rejected.
--
-- This is the half that a port which grants guardedness unconditionally
-- fails, and it is the reason the pair exists: accepting here is not a lost
-- test case, it is a corecursive definition admitted without the flag that
-- licenses it.
{-# OPTIONS --no-guardedness #-}
module RejCopatternNoGuardedness where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

record Stream (A : Set) : Set where
  coinductive
  field
    hd : A
    tl : Stream A
open Stream

repeat : Nat → Stream Nat
hd (repeat n) = n
tl (repeat n) = repeat n
