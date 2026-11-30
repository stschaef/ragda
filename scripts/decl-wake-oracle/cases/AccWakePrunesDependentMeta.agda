{-# OPTIONS --without-K #-}
module AccWakePrunesDependentMeta where

open import Agda.Primitive

data _＝_ {ℓ} {X : Set ℓ} (x : X) : X → Set ℓ where
  refl : x ＝ x

transport : ∀ {u v} {X : Set u} (A : X → Set v) {x y : X} → x ＝ y → A x → A y
transport A refl a = a

dependent-Id : ∀ {u v} {X : Set u} (Y : X → Set v) {x₀ x₁ : X} → x₀ ＝ x₁ → Y x₀ → Y x₁ → Set v
dependent-Id Y refl y₀ y₁ = y₀ ＝ y₁

syntax dependent-Id Y e y₀ y₁ = y₀ ＝⟦ Y , e ⟧ y₁

is-prop : ∀ {u} → Set u → Set u
is-prop P = (p q : P) → p ＝ q

is-set : ∀ {u} → Set u → Set u
is-set X = {x y : X} → is-prop (x ＝ y)

postulate
  X : Set
  Y : X → X → Set
  X-is-set : is-set X
  lemma : (f : X) → f ＝ f

thm : (a : X) (f : X) (g h : Y a f) → g ＝⟦ (λ - → Y a -) , lemma f ⟧ h → g ＝ h
thm a f g h q = transport (λ - → _ ＝⟦ _ , - ⟧ _) (X-is-set _ _) q
