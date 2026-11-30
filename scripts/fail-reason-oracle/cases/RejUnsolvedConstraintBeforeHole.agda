-- tag: UnsolvedConstraints
-- A hole declared before the stuck constraint still loses to it: the
-- constraint's range is noRange, which sorts first.
module RejUnsolvedConstraintBeforeHole where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data _==_ {A : Set} (x : A) : A → Set where
  refl : x == x

id : {A : Set} → A → A
id x = x

x : Nat
x = suc ?

test : let X : Nat
           X = _
       in X == suc X
test = refl
