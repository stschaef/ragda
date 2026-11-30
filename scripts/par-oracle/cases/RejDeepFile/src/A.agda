module A where
data N : Set where
  z : N
  s : N -> N
data Bool : Set where
  t f : Bool
data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x
