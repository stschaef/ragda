module M where
data N : Set where
  z : N
  s : N -> N
data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x
private
bad : z == s z
bad = refl
