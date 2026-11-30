-- AccRefineExtLam's must-fail twin.  In `claim`, the lambda's clauses each
-- refine the enclosing `n` to `suc b`.  In the first clause both sides reduce
-- to `b`, so `refl` checks.  In the second, `test (suc b) (fs b _) = zero`
-- while `pred (suc b) = b`, so `refl` must not check: accepting it would
-- prove `zero ≡ b` for every `b`.
module RejRefineExtLamLeak where

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

data _≡_ {A : Set} (x : A) : A -> Set where
  refl : x ≡ x

data Fin : Nat -> Set where
  fz : (b : Nat) -> Fin (suc b)
  fs : (b : Nat) -> Fin b -> Fin (suc b)

pred : Nat -> Nat
pred zero    = zero
pred (suc n) = n

test : (n : Nat) -> Fin n -> Nat
test n = λ { (fz b) → b ; (fs b _) → zero }

claim : (n : Nat) (i : Fin n) -> test n i ≡ pred n
claim n = λ { (fz b) → refl ; (fs b _) → refl }
