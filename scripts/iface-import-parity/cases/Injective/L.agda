module L where

data D : Set where
  a b : D

data N : Set where
  z : N
  s : N → N

-- Constructor-headed, so `checkInjectivity` gives it an inverse (`funInv`).
f : D → N
f a = z
f b = s z

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x
