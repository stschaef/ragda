-- AccEtaExpandClause's must-fail twin: `g` calls `f (suc n) y` -- no
-- decrease against `f`'s eta-expanded pattern `x` -- so the cycle
-- f → g → f does not terminate and agda rejects it.  An eta-expansion that
-- mis-numbered the new variables against the old patterns could invent the
-- decrease.
module RejEtaExpandClause where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

f : Nat → Nat → Nat
g : Nat → Nat → Nat → Nat
f = g zero
g m zero    y = y
g m (suc n) y = f (suc n) y
