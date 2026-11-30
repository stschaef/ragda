-- etaExpandVarStrategy (Unify.hs:398): `zero =?= R.a r` has a projection of
-- the variable `r` on one side, so `r` is eta-expanded to `(a1 , b1)` and
-- `a1 := zero` is then a Solution.
module AccEtaExpandVar where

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

f : (r : R) -> D (R.a r) -> R.a r == zero
f r d = refl
