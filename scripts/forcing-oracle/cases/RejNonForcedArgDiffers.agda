-- Conversion skips a *forced* constructor argument (compareElims, `isForced
-- for`), never a non-forced one.  In `c : (n m : Nat) → D n` only `n` is
-- forced; `c 0 1` and `c 0 2` differ in `m`, so `refl` must not check.  A
-- forcing analysis that marked everything forced would accept this.
module RejNonForcedArgDiffers where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

data D : Nat → Set where
  c : (n m : Nat) → D n

p : c zero (suc zero) ≡ c zero (suc (suc zero))
p = refl
