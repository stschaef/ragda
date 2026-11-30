{-# OPTIONS --cubical #-}
module Main where

-- Both data modules are imported (and so checked) before the cubical
-- primitives; warm, their images must carry defineCompData's hcomp-D.
open import Agda.Builtin.Nat
open import LocalNat
open import Agda.Primitive.Cubical renaming (primHComp to hcomp)
open import Agda.Builtin.Cubical.Path

refl : ∀ {ℓ} {X : Set ℓ} {x : X} → x ≡ x
refl {x = x} = λ _ → x

t : (φ : I) (n : Nat) → hcomp {φ = φ} (λ _ _ → suc n) (suc n) ≡ suc (hcomp {φ = φ} (λ _ _ → n) n)
t φ n = refl

u : (φ : I) (n : N) → hcomp {φ = φ} (λ _ _ → su n) (su n) ≡ su (hcomp {φ = φ} (λ _ _ → n) n)
u φ n = refl
