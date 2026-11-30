{-# OPTIONS --cubical #-}
module AccPrimNatFirstSuc where
open import Agda.Builtin.Nat
open import Agda.Primitive.Cubical renaming (primHComp to hcomp; primComp to comp)
open import Agda.Builtin.Cubical.Path
refl : ∀ {ℓ} {X : Set ℓ} {x : X} → x ≡ x
refl {x = x} = λ _ → x
-- Nat is checked before Agda.Primitive.Cubical is imported: hcomp-D exists all the same
t : (φ : I) (n : Nat) → hcomp {φ = φ} (λ _ _ → suc n) (suc n) ≡ suc (hcomp {φ = φ} (λ _ _ → n) n)
t φ n = refl
