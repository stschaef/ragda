-- The headline accepting case: a productive corecursive definition by
-- copatterns, which passes ONLY because `--guardedness` lets the (0,0) corner
-- of the call matrix count as evidence.
--
-- `tl (repeat n) = repeat n` gives `projsCaller = 1` (the coinductive `tl` on
-- the left), `projsCallee = 0`, hence `decr True 1 = Decr 1` in the corner and
-- nothing on the diagonal.  `terminationCounterexample` splits that corner off
-- the diagonal and only looks at it when `guardednessOption` is on.
--
-- Its twin is `RejCopatternNoGuardedness`, the same file with
-- `--no-guardedness`.  Read the two together: a port that ignores the flag
-- passes one of them and fails the other whichever way it is wrong.
{-# OPTIONS --guardedness #-}
module AccCopatternGuarded where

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
