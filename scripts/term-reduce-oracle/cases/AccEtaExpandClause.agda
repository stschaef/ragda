-- etaExpandClause (TypeChecking/Functions.hs:40), Succeed/Issue2376's shape:
-- `f = g zero` at type `Nat → Nat → Nat` is checked as `f x y = g zero x y`,
-- so `g`'s call `f n y` compares with `f`'s pattern `x` and decreases through
-- `g`'s `suc n`.
module AccEtaExpandClause where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

f : Nat → Nat → Nat
g : Nat → Nat → Nat → Nat
f = g zero
g m zero    y = y
g m (suc n) y = f n y
