module RejImportWithArgsAmbiguous where
-- tag: AmbiguousName
-- AmbiguousNameFromImportParameterized: the opened module and its applied
-- copy both bring a `Bla` into scope, and the copy's is a fresh name.

data Bool : Set where
  true false : Bool

open import FrParamMod
open import FrParamMod Bool true

postulate
  bla : Bla
