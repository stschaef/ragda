{-# OPTIONS --without-K #-}
module RejEtaVarPiProjVar where
-- AccEtaVarPiProjVar without the unit equation: the unifier really is stuck
-- (agda: SplitError.UnificationStuck).

open import Agda.Primitive

record Σ {u v} {X : Set u} (Y : X → Set v) : Set (u ⊔ v) where
  constructor _,_
  field
   pr₁ : X
   pr₂ : Y pr₁
open Σ public

data _＝_ {u} {X : Set u} : X → X → Set u where
  refl : {x : X} → x ＝ x

id : ∀ {u} {X : Set u} → X → X
id x = x

module gsip {u} (S : Set u → Set u)
  (S-equiv : (A B : Σ S) → (pr₁ A → pr₁ B) → Set u)
  (S-transport : (A : Σ S) (s : S (pr₁ A)) (υ : S-equiv A (pr₁ A , s) id) → s ＝ pr₂ A)
  where

module monoids (u : Level) (P : Set u) where

 S : Set u → Set u
 S X = Σ {X = X → X → X} (λ _ → X)

 mul : (A' : Σ S) → pr₁ A' → pr₁ A' → pr₁ A'
 mul (X , (_·_ , e)) = _·_

 unit : (A' : Σ S) → pr₁ A'
 unit (X , (_·_ , e)) = e

 open gsip S
       (λ A' B' f → (λ (x x' : pr₁ A') → f (mul A' x x')) ＝ (λ x x' → mul B' (f x) (f x')))
       (λ {A' m refl → refl})
