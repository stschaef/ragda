-- A pattern-matching lambda refines a variable of the enclosing clause
-- (Succeed/Issue4259's shape): the lambda's left-hand side has the enclosing
-- `n` in its problem.
module AccRefineExtLam where

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

data Fin : Nat -> Set where
  fz : (b : Nat) -> Fin (suc b)
  fs : (b : Nat) -> Fin b -> Fin (suc b)

pred : Nat -> Nat
pred zero    = zero
pred (suc n) = n

test : (n : Nat) -> Fin n -> Nat
test n = λ { (fz b) → b ; (fs b _) → pred n }
