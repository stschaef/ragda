{-# OPTIONS --cubical #-}
module RejPrimNatFirstCompBase where
open import Agda.Builtin.Nat
open import Agda.Primitive.Cubical renaming (primHComp to hcomp; primComp to comp)
open import Agda.Builtin.Cubical.Path
refl : ∀ {ℓ} {X : Set ℓ} {x : X} → x ≡ x
refl {x = x} = λ _ → x
Ex : (i : I) (p : I → Nat) → Nat
Ex i p = comp (λ i → Nat) (λ { k (i = i1) → suc (p k)}) (suc (p i0))
t : ∀ i p → Ex i p ≡ suc (p i0)
t i p = refl
