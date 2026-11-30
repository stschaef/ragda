{-# OPTIONS --cubical #-}
module RejPrimLocalSuBase where
open import PrimLocalNat
open import Agda.Primitive.Cubical renaming (primHComp to hcomp; primComp to comp)
open import Agda.Builtin.Cubical.Path
refl : ∀ {ℓ} {X : Set ℓ} {x : X} → x ≡ x
refl {x = x} = λ _ → x
t : (φ : I) (n : N) → hcomp {φ = φ} (λ _ _ → su n) (su n) ≡ su n
t φ n = refl
