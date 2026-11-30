module AccConPatternCopiesOneFits where
-- The twin of RejConPatternCopiesBothFit: at `Foo.D true` only the `True`
-- copy passes checkConstructorParameters, so `c` is unambiguous.  Pinned by
-- refl on the field the match binds.

data Bool : Set where
  true false : Bool

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

module Foo (b : Bool) where
  data D : Set where
    c : Bool -> D

open module True  = Foo true
open module False = Foo false

test : Foo.D true -> Bool
test (c x) = x

_ : test (Foo.c false) == false
_ = refl
