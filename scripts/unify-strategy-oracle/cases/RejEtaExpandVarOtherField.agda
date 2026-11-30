-- AccEtaExpandVar's must-fail twin: the match fixes field `a`, not `b`, so
-- `R.b r == zero` does not hold.  An EtaExpandVar that solved the wrong field
-- would accept this.
module RejEtaExpandVarOtherField where

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

record R : Set where
  constructor _,_
  field
    a b : Nat

data D : Nat -> Set where
  d : D zero

f : (r : R) -> D (R.a r) -> R.b r == zero
f r d = refl
