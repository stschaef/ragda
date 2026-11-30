-- tag: UnsolvedConstraints
-- The occurs check re-parks `_X = suc _X`; the leftover ValueCmp has no
-- range, so [UnsolvedConstraints] is printed before the positioned
-- [UnsolvedMetaVariables] (test/Fail/OccursCheck1).
module RejUnsolvedOccursConstraint where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data _==_ {A : Set} (x : A) : A → Set where
  refl : x == x

test : let X : Nat
           X = _
       in X == suc X
test = refl
