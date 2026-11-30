module AccPolarityInside where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

abstract
  ignore : Bool → Bool
  ignore _ = true

  ok : ignore true ≡ ignore false
  ok = refl
