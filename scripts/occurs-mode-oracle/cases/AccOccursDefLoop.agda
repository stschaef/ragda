module AccOccursDefLoop where

-- Twin of RejOccursDefLoop with d's body given: `_X := d` looks into d's
-- body (it is in the mutual block), finds no `_X`, and is solved.
postulate
  A : Set
  a : A

data B : Set where
  inn : A → B

out : B → A
out (inn a) = a

postulate
  P : (y : A) (z : B) → Set
  p : (x : B) → P (out x) x

mutual
  {-# TERMINATING #-}
  d : B
  d = inn a

  g : P (out d) d
  g = p _
