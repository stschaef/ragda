{-# OPTIONS --cubical #-}
-- Both sides of a comparison are hcomp at a frozen generalisable type ?A, so
-- both are blocked on ?A; upstream's checkDefinitionalEquality compares them
-- purely and parks the constraint on the metas the comparison needs, which
-- are solved moments later.  Cubical.Foundations.Path's Square→compPathΩ².
module AccBothBlockedGeneralized where

open import Agda.Primitive
open import Agda.Primitive.Cubical
  renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_; primHComp to hcomp)
open import Agda.Builtin.Cubical.Path

private
  variable
    ℓ ℓ' : Level
    A : Set ℓ

refl : {x : A} → x ≡ x
refl {x = x} = λ _ → x

_∙_ : {x y z : A} → x ≡ y → y ≡ z → x ≡ z
(p ∙ q) i = hcomp (λ j → λ { (i = i0) → p i0 ; (i = i1) → q j }) (p i)

cong : {x y : A} {B : A → Set ℓ'} (f : (a : A) → B a) (p : x ≡ y)
     → PathP (λ i → B (p i)) (f x) (f y)
cong f p i = f (p i)

Square : {a₀₀ a₀₁ : A} (a₀₋ : a₀₀ ≡ a₀₁) {a₁₀ a₁₁ : A} (a₁₋ : a₁₀ ≡ a₁₁)
         (a₋₀ : a₀₀ ≡ a₁₀) (a₋₁ : a₀₁ ≡ a₁₁) → Set _
Square a₀₋ a₁₋ a₋₀ a₋₁ = PathP (λ i → a₋₀ i ≡ a₋₁ i) a₀₋ a₁₋

T : {a : A} (sq : Square (λ _ → a) refl refl refl) (q : refl ∙ refl ≡ refl ∙ refl)
  → q ≡ cong (_∙ refl) sq → Set₁
T _ _ _ = Set
