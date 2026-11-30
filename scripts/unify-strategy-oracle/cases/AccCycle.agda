-- dataStrategy's Cycle (Unify.hs:343): `suc n =?= n` has no solution, since
-- `n` occurs strongly rigidly (under `suc`) on the other side.  So `q2`
-- cannot build `Q (suc n) (suc n)` and the one clause covers.
module AccCycle where

data Bool : Set where
  true false : Bool

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

data Q : Nat -> Nat -> Set where
  q1 : (n : Nat) -> Q n n
  q2 : (m : Nat) -> Q m (suc m)

f : (n : Nat) -> Q (suc n) (suc n) -> Bool
f n (q1 .(suc n)) = true
