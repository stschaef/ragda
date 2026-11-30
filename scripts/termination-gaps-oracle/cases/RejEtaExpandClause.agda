-- The neighbour of `AccEtaExpandClause`.  `f = g` is checked as
-- `f x y = g x y`, so `g (suc n) m` calls `g (suc n) n`: the first argument
-- is unchanged, the second is unrelated, and `g 1 0 = g 1 0 = …` really
-- loops.
--
-- Must-fail: apply the body to the new variables in the wrong order
-- (`f x y = g y x`) and the composed call becomes `g (suc n) m → g n (suc n)`,
-- a descent on the first argument: WRONG-ACCEPT.
module RejEtaExpandClause where

open import Agda.Builtin.Nat

f : Nat → Nat → Nat
g : Nat → Nat → Nat
f = g
g zero    m = m
g (suc n) m = f (suc n) n
