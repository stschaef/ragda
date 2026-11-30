-- A with nested in a with under a constructor pattern.  The inner
-- with-clause inherits the parent's stripped patterns (`suc n`, `b`), which
-- live in the outer with-function's argument context; `updateRHS`
-- (Rules/Def.hs:745) moves them to the context of the outer with-clause's
-- left-hand side before the inner with-function is built.  The equation
-- `f (suc n) true ≡ n` then holds by refl.
module AccNestedWithCon where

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
...   | m = m

check : (n : Nat) -> f (suc n) true ≡ n
check n = refl
