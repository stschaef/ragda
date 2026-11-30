module AccConParamsFromTarget where
-- The special path of checkConstructorApplication: parameters read off the
-- expected type, inside and outside a parameterised module (whose own
-- parameters `conPars` counts), for data and record constructors, with
-- `_` and named parameter arguments dropped.

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

module M (X : Set1) where
  data D (A : Set1) (B : Set) : Set where
    d : B -> D A B
  x : D X Nat
  x = d zero
  y : D Set Nat
  y = d {A = _} {B = Nat} (suc zero)
  z : D Set Nat
  z = d {_} {_} zero

open M

w : D Set Set Nat
w = d zero

record R (A : Set) : Set where
  constructor mk
  field f : A

r : R Nat
r = mk zero

r' : R Nat
r' = mk {A = _} zero

r'' : R Nat
r'' = mk {Nat} zero
