-- etaExpandClause appends the new variables in telescope order
-- (`teleNamedArgs tel`).  `f = g` is checked as `f x y = g x y`; `g` calls
-- `f (suc n) n`, which loops (`g 1 0 = f 1 0 = g 1 0`) and which agda
-- rejects.  Appending them reversed (`f y x`) would make `f`'s second
-- column decrease on every second turn of the cycle.
module RejEtaExpandClauseOrder where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

f : Nat → Nat → Nat
g : Nat → Nat → Nat
f = g
g zero    m = m
g (suc n) m = f (suc n) n
