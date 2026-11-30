-- A Deletion refines nothing: after `h b refl`, `b` is still the `b` that
-- was passed in.  `T (h true refl)` is `T true = Unit`, so `w` checks iff the
-- clause returns its argument.  RejDeleteKeepsVar is the swapped sibling.
module AccDeleteKeepsVar where

data Bool : Set where
  true false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

T : Bool -> Set
T true  = Unit
T false = Empty

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

h : (b : Bool) -> b == b -> Bool
h b refl = b

w : T (h true refl)
w = unit
