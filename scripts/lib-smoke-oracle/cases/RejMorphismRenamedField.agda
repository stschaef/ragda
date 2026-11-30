module RejMorphismRenamedField where

open import Smoke.Base
open import Smoke.Category
import Smoke.Morphism as Mor
open Mor (Sets 0ℓ)

not : Bool → Bool
not true  = false
not false = true

not-iso : Bool ≅ Bool
not-iso = record
  { from = not
  ; to   = not
  ; iso  = record
    { isoˡ = λ { true → refl ; false → refl }
    ; isoʳ = λ { true → refl ; false → refl }
    }
  }

not² : Bool ≅ Bool
not² = ≅-trans not-iso (≅-sym not-iso)

-- The field is `isEquivalence`; `isEquiv` is only how Smoke.Morphism
-- respelled its projection.
open import Smoke.Base using () renaming (isEquivalence to isEquiv)

s : Setoid _ _
s = record { Carrier = Bool ; _≈_ = _≡_ ; isEquiv = ≡-isEquivalence }
