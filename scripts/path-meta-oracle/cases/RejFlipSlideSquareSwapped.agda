{-# OPTIONS --cubical #-}
-- AccFlipSlideSquare with `rCoh2`'s square transposed (still well-typed):
-- flip-then-unslide does not produce it.  Rejected by agda 2.9.0; the
-- endpoint the ill-named `a₀₀` records must not be what makes the two
-- squares meet.
module RejFlipSlideSquareSwapped where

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
  rCoh2 (g , ε) = Σ ((a : A) → g (f a) ≡ a) λ η → ∀ x → Square (λ i → f (η x i)) refl (ε (f x)) refl

  step1 : Σ _ rCoh1 ≃ Σ _ rCoh2
  step1 = Σ-cong-equiv-snd (λ s → Σ-cong-equiv-snd
                             λ η → equivΠCod
                               λ x → compEquiv (flipSquareEquiv {a₀₀ = f x}) (invEquiv slideSquareEquiv))
