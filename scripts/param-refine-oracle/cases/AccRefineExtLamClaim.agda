-- RejRefineExtLamLeak with the second clause of `test` fixed to `b`: both
-- clauses of the lambda in `claim` now hold by refl under their own
-- refinement `n := suc b`.
module AccRefineExtLamClaim where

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
test n = λ { (fz b) → b ; (fs b _) → b }

claim : (n : Nat) (i : Fin n) -> test n i ≡ pred n
claim n = λ { (fz b) → refl ; (fs b _) → refl }
