{-# OPTIONS --cubical #-}
-- Cubical.Foundations.Equiv.Properties.isPropIsHAEquiv's second step,
-- standalone (the 2026-10-30 census: [UnequalTerms], a wrong reject that
-- blocked 12 sample modules).
--
-- `flipSquareEquiv {a₀₀ = f x}` names a start point the square does not
-- have (it starts at `f (g (f x))`); nothing re-checks it.  Upstream accepts
-- because it never reduces an open meta's own `IApply` at an endpoint
-- (`maybeFastReduceTerm`, `Fast.hs`), so `_a₀₋ i0` waits for
-- `_a₀₋ := λ i → f (η x i)` instead of becoming `f x`; and because
-- `compareAs` dispatches on *instantiated* heads, so the boundary twin
-- `_t` of `_a₋` is solved `_t := _a₁₋`, not `_a₁₋ := _t`.
module AccFlipSlideSquare where

open import Agda.Primitive
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma

private
  variable
    ℓ ℓ' : Level
    A B C : Set ℓ

refl : {x : A} → x ≡ x
refl {x = x} _ = x

Square : {a₀₀ a₀₁ : A} (a₀₋ : a₀₀ ≡ a₀₁) {a₁₀ a₁₁ : A} (a₁₋ : a₁₀ ≡ a₁₁)
         (a₋₀ : a₀₀ ≡ a₁₀) (a₋₁ : a₀₁ ≡ a₁₁) → Set _
Square a₀₋ a₁₋ a₋₀ a₋₁ = PathP (λ i → a₋₀ i ≡ a₋₁ i) a₀₋ a₁₋

postulate
  isEquiv : {A : Set ℓ} {B : Set ℓ'} → (A → B) → Set (ℓ ⊔ ℓ')

_≃_ : Set ℓ → Set ℓ' → Set (ℓ ⊔ ℓ')
A ≃ B = Σ (A → B) isEquiv

postulate
  compEquiv : A ≃ B → B ≃ C → A ≃ C
  invEquiv : A ≃ B → B ≃ A
  equivΠCod : {F : A → Set ℓ} {G : A → Set ℓ'}
            → ((a : A) → F a ≃ G a) → ((a : A) → F a) ≃ ((a : A) → G a)
  Σ-cong-equiv-snd : {F : A → Set ℓ} {G : A → Set ℓ'}
            → ((a : A) → F a ≃ G a) → Σ A F ≃ Σ A G

module _ {a₀₀ a₀₁ : A} {a₀₋ : a₀₀ ≡ a₀₁} {a₁₀ a₁₁ : A} {a₁₋ : a₁₀ ≡ a₁₁}
         {a₋₀ : a₀₀ ≡ a₁₀} {a₋₁ : a₀₁ ≡ a₁₁} where
  postulate flipSquareEquiv : Square a₀₋ a₁₋ a₋₀ a₋₁ ≃ Square a₋₀ a₋₁ a₀₋ a₁₋

module _ {a₀₀ a₁₁ : A} {a₋ : a₀₀ ≡ a₁₁} {a₁₀ : A} {a₁₋ : a₁₀ ≡ a₁₁}
         {a₋₀ : a₀₀ ≡ a₁₀} where
  postulate slideSquareEquiv : Square a₋ a₁₋ a₋₀ refl ≃ Square refl a₁₋ a₋₀ a₋

module _ {f : A → B} where
  hasSection : Set _
  hasSection = Σ (B → A) λ g → (b : B) → f (g b) ≡ b

  rCoh1 : hasSection → Set _
  rCoh1 (g , ε) = Σ ((a : A) → g (f a) ≡ a) λ η → ∀ x → (λ i → f (η x i)) ≡ ε (f x)

  rCoh2 : hasSection → Set _
  rCoh2 (g , ε) = Σ ((a : A) → g (f a) ≡ a) λ η → ∀ x → Square (ε (f x)) refl (λ i → f (η x i)) refl

  step1 : Σ _ rCoh1 ≃ Σ _ rCoh2
  step1 = Σ-cong-equiv-snd (λ s → Σ-cong-equiv-snd
                             λ η → equivΠCod
                               λ x → compEquiv (flipSquareEquiv {a₀₀ = f x}) (invEquiv slideSquareEquiv))
