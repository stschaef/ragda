-- As AccSameMetaInstantiatedArgs, but `Y x y := y`: the third equation is
-- `X y y ≡ X x x`, both positions differ, X is pruned to a constant, and
-- `X x x ≡ suc x` has no solution.  Reading `Y x y` as anything but `y`
-- would accept.
module RejSameMetaInstantiatedArgs where

data _≡_ {A : Set} (a : A) : A → Set where
  refl : a ≡ a

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

test : let X : Nat → Nat → Nat
           X = _
           Y : Nat → Nat → Nat
           Y = _
       in (C : Set) →
          (({x y : Nat} → Y x y ≡ y) →
           ({x y : Nat} → X (Y x y) y ≡ X x x) →
           ({x y : Nat} → X x x ≡ suc x) → C) → C
test C k = k refl refl refl
