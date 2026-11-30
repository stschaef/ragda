-- AccDeleteKeepsVar's sibling: `S true = Empty`, so `w` must NOT check.
module RejDeleteKeepsVar where

data Bool : Set where
  true false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

S : Bool -> Set
S true  = Empty
S false = Unit

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

h : (b : Bool) -> b == b -> Bool
h b refl = b

w : S (h true refl)
w = unit
