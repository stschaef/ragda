-- etaExpandClause raises the clause's own patterns past the new variables
-- (`raise n ps`).  In `h (suc n) = λ y → h y (suc y)` the expanded clause is
-- `h (suc n) y = h y (suc y)`, which loops (`h 1 2 = h 2 3 = …`) and which
-- agda rejects.  Without the raise, `n` and the new `y` would share an index
-- and `y` would look like a subterm of `suc n`.
module RejEtaExpandClauseRaise where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

h : Nat → Nat → Nat
h zero    = λ y → y
h (suc n) = λ y → h y (suc y)
