module RejOccursDefLoop where

-- Issue585t with the termination checker silenced: `_Y := out d` would make
-- `d = inn (out d)`.  The ordinary meta `_Y` runs the occurs check into the
-- mutual block, finds itself in d's body, and stays unsolved, so agda
-- rejects.  Without that look-in the loop would be accepted.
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
  d = inn _

  g : P (out d) d
  g = p _
