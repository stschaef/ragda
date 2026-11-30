{-# OPTIONS --injective-type-constructors #-}
module RejInjTyConAbstract where
open import Agda.Builtin.Equality
open import Agda.Builtin.Bool
data ⊥ : Set where
abstract
  f : Bool → Bool
  f x = true
  same : f true ≡ f false
  same = refl
-- Outside the block f is an AbstractDefn: no injectivity (#2250).
not-same : f true ≡ f false → ⊥
not-same ()
absurd : ⊥
absurd = not-same same
