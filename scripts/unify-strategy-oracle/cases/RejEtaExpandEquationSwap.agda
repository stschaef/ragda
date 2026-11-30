-- AccEtaExpandEquation's must-fail twin: the first constructor argument is
-- `fst p`, not `snd p`.  An EtaExpandEquation that paired the fields with
-- the wrong sides would accept this.
module RejEtaExpandEquationSwap where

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

g : (d : D p) -> f d == snd p
g (c x y) = refl
