-- Succeed/PruningNonMillerPattern.  Once `Y x y := x`, the third equation is
-- `X x y ≡ X x x`: the same meta with variable spines, so `intersectVars`
-- prunes X's second argument.  The argument `Y x y` must be read through
-- Y's solution (upstream's synEq hands it over instantiated).
module AccSameMetaInstantiatedArgs where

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
          (({x y : Nat} → X x x ≡ suc (Y x y)) →
           ({x y : Nat} → Y x x ≡ x) →
           ({x y : Nat} → X (Y x y) y ≡ X x x) → C) → C
test C k = k refl refl refl
