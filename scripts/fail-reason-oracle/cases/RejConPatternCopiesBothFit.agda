module RejConPatternCopiesBothFit where
-- tag: CantResolveOverloadedConstructorsTargetingSameDatatype
-- Issue4135: both copies of `c` fit `Foo.D _`, each by solving `_` its own
-- way; upstream refuses to choose.

data Bool : Set where
  true false : Bool

module Foo (b : Bool) where
  data D : Set where
    c : D

open module True  = Foo true
open module False = Foo false

test : Foo.D _ -> Bool
test c = true
