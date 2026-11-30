module AccMorphism where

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

_ : _≅_.from not² true ≡ true
_ = refl

_ : _≅_.to (IsEquivalence.sym′ ≅-equiv′ not-iso) false ≡ true
_ = refl

_ : two ≡ 2
_ = refl
