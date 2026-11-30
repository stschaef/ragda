data N : Set where
  zero : N
  suc  : N -> N

data Bool : Set where
  true  : Bool
  false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

data Vec (A : Set) : N -> Set where
  nil  : Vec A zero
  cons : {n : N} -> A -> Vec A n -> Vec A (suc n)

data Ix : Bool -> Set where
  mk : Ix true

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

T : Bool -> Set
T true  = Unit
T false = Empty

S : Bool -> Set
S true  = Empty
S false = Unit
