-- A use of the instance copy elaborates to the original projection of the
-- instance that is found.
module AccInstCopyUse where
open import Prelude0

record Dflt (A : Set) : Set where
  field
    dflt : A

open Dflt {{...}}

instance
  DfltBool : Dflt Bool
  DfltBool = record { dflt = true }

w : T dflt
w = unit
