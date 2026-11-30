-- RejNonForcedArgDiffers's sibling: equal non-forced arguments, `refl`
-- checks; and the forced `n` is matched as a dot pattern in `get`.
module AccForcedArgSame where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

data D : Nat → Set where
  c : (n m : Nat) → D n

p : c zero (suc zero) ≡ c zero (suc zero)
p = refl

get : (k : Nat) → D k → Nat
get .k (c k m) = m

q : get zero (c zero (suc zero)) ≡ suc zero
q = refl
