-- `etaExpandClause` (`TypeChecking/Functions.hs:40`), as `termClause` uses
-- it: `~/agda/test/Succeed/Issue2376.agda` cut down to two arguments.
-- `f = g 0` is checked as `f x y = g 0 x y`, so the call `f n` in `g` has
-- columns to compare against and the descent `suc n > n` through `f`'s first
-- argument is visible.
module AccEtaExpandClause where

open import Agda.Builtin.Nat

f : Nat → Nat → Nat
g : Nat → Nat → Nat → Nat
f = g 0
g m zero    y = y
g m (suc n) y = f n y

-- The clause type is a `Pi` only after unfolding `T`: `telView` reduces.
T : Set
T = Nat → Nat → Nat

f′ : T
g′ : Nat → Nat → Nat → Nat
f′ = g′ 0
g′ m zero    y = y
g′ m (suc n) y = f′ n y
