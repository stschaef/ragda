module RejPolarityLeak where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

-- `ignore`'s argument is unused, so its polarity is Nonvariant.  Outside
-- the block that must not be visible: comparing `ignore true` with
-- `ignore false` has to compare the arguments.
abstract
  ignore : Bool → Bool
  ignore _ = true

leak : ignore true ≡ ignore false
leak = refl
