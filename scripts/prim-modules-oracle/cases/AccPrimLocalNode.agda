{-# OPTIONS --cubical #-}
module AccPrimLocalNode where
open import PrimLocalNat
open import Agda.Primitive.Cubical renaming (primHComp to hcomp; primComp to comp)
open import Agda.Builtin.Cubical.Path
refl : ∀ {ℓ} {X : Set ℓ} {x : X} → x ≡ x
refl {x = x} = λ _ → x
t : (φ : I) (l : T) (n : N) → hcomp {φ = φ} (λ _ _ → node l n) (node l n) ≡ node (hcomp {φ = φ} (λ _ _ → l) l) (hcomp {φ = φ} (λ _ _ → n) n)
t φ l n = refl
