module ConeOkLib where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

double : Nat → Nat
double zero    = zero
double (suc n) = suc (suc (double n))
