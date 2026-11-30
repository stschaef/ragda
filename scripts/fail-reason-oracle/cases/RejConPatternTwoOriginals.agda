module RejConPatternTwoOriginals where
-- tag: AmbiguousConstructor
-- `c` names two different constructors of the same data type; both fit, and
-- they are different original constructors (Rules/LHS.hs:1907).

data Bool : Set where
  true false : Bool

module M where
  data D : Set where
    c1 c2 : D

open M using (D)
open M using () renaming (c1 to c)
open M using () renaming (c2 to c)

f : D -> Bool
f c = true
