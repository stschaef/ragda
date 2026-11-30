-- etaExpandEquationStrategy (Unify.hs:433), Succeed/Issue455's shape:
-- `pair x y =?= p` at the eta record `Fork` with `p` a postulate is split
-- into `x =?= fst p` and `y =?= snd p`, both Solutions.
module AccEtaExpandEquation where

postulate A : Set

record Fork : Set where
  constructor pair
  field
    fst snd : A
open Fork

data _==_ {X : Set} (x : X) : X -> Set where
  refl : x == x

data D : Fork -> Set where
  c : (x y : A) -> D (pair x y)

postulate p : Fork

f : D p -> A
f (c x y) = x

g : (d : D p) -> f d == fst p
g (c x y) = refl
