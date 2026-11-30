module RejPolarity where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

-- The unused argument's Nonvariant polarity must not be visible outside.
opaque
  ignore : Bool → Bool
  ignore _ = true

leak : ignore true ≡ ignore false
leak = refl
