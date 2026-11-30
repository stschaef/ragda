module AccPolarityUnfolded where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

opaque
  ignore : Bool → Bool
  ignore _ = true

opaque
  unfolding ignore
  ok : ignore true ≡ ignore false
  ok = refl
