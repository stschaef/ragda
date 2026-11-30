{-# OPTIONS --cubical #-}
module RejPrimLocalZeSu where
open import PrimLocalNat
open import Agda.Primitive.Cubical renaming (primHComp to hcomp; primComp to comp)
open import Agda.Builtin.Cubical.Path
refl : ∀ {ℓ} {X : Set ℓ} {x : X} → x ≡ x
refl {x = x} = λ _ → x
t : (φ : I) → hcomp {φ = φ} (λ _ _ → ze) ze ≡ su ze
t φ = refl
