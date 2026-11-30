-- AccNestedWithCon's must-fail twin: the inner with returns `zero`, so
-- `f (suc n) true ≡ n` is false for `n = suc zero` and `refl` must not
-- check.
module RejNestedWithCon where

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

data Bool : Set where
  true false : Bool

data _≡_ {A : Set} (x : A) : A -> Set where
  refl : x ≡ x

f : Nat -> Bool -> Nat
f zero    b = zero
f (suc n) b with b
... | false = zero
... | true with n
...   | m = zero

check : (n : Nat) -> f (suc n) true ≡ n
check n = refl
