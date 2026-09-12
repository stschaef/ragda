-- **The load-bearing must-fail.**  A corecursive definition whose recursive
-- call is *not* under anything guarding: the call sits under the same
-- projection it is being defined at, so `projsCaller - projsCallee = 0` and
-- the corner is `Le`, which is not `decreasing`.
--
-- `tl loop = tl loop` is non-productive: `tl` of it is `tl` of it.  Granting
-- guardedness here would accept a `Stream` that never yields a second element,
-- and `Stream` is inhabited-looking but never forced — with a `T true = Unit;
-- T false = Empty` payload the same shape gives a closed inhabitant of the
-- empty type.
--
-- `--guardedness` is ON, so this is not a case that passes by the flag being
-- ignored: the flag is on and the answer must still be "no".
{-# OPTIONS --guardedness #-}
module RejUnguardedCorecursion where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

record Stream (A : Set) : Set where
  coinductive
  field
    hd : A
    tl : Stream A
open Stream

loop : Stream Nat
hd loop = zero
tl loop = tl loop
