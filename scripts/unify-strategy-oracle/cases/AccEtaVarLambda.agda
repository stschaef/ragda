-- isEtaVar's Pi case (Records.hs:1000): `\ x y -> h x y` is the variable `h`
-- up to eta, so `\ x y -> h x y =?= q` is a Solution `h := q`.
module AccEtaVarLambda where

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

postulate q : Nat -> Nat -> Nat

data D : (Nat -> Nat -> Nat) -> Set where
  c : (h : Nat -> Nat -> Nat) -> D (\ x y -> h x y)

f : D q -> Nat
f (c h) = h zero zero

g : (d : D q) -> f d == q zero zero
g (c h) = refl
