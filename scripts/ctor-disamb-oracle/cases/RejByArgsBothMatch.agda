-- `AccBlockedByArgs` with `A.c`'s domain the parameter `Y`.  `A.c`'s skeleton
-- is `[Nothing]` (a bound variable is not a `Def`), which `match`es any
-- argument; `B.c`'s `[Nat]` matches too.  Two survivors: upstream postpones
-- for ever and `agda` 2.9.0 rejects (unsolved constraints).  A port that
-- picked the first candidate, or the "most specific" one, accepts this.
module RejByArgsBothMatch where

data Nat : Set where
  zero : Nat

data A (Y : Set) : Set where
  c : Y → A Y

data B : Set where
  c : Nat → B

n : Nat
n = zero

postulate
  P : {X : Set} → X → Set
  p : {X : Set} (x : X) → P x

bad : P (c n)
bad = p _
