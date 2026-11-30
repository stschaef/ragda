-- Twin of AccInstCopyUse.
module RejInstCopyUse where
open import Prelude0

record Dflt (A : Set) : Set where
  field
    dflt : A

open Dflt {{...}}

instance
  DfltBool : Dflt Bool
  DfltBool = record { dflt = false }

w : T dflt
w = unit
