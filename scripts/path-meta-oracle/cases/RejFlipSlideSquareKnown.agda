{-# OPTIONS --cubical #-}
-- AccFlipSlideSquare's ill-named start point, checked against a type that is
-- already known: the square's start `f (g (f x))` meets `a₀₀ = f x` and
-- `g (f x) ≠ x`.  Rejected by agda 2.9.0; leaving `_a₀₋ i0` blocked must
-- not let this through.
module RejFlipSlideSquareKnown where

open import Agda.Primitive
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma

private
  variable
    ℓ ℓ' : Level
    A B : Set ℓ

Square : {a₀₀ a₀₁ : A} (a₀₋ : a₀₀ ≡ a₀₁) {a₁₀ a₁₁ : A} (a₁₋ : a₁₀ ≡ a₁₁)
         (a₋₀ : a₀₀ ≡ a₁₀) (a₋₁ : a₀₁ ≡ a₁₁) → Set _
Square a₀₋ a₁₋ a₋₀ a₋₁ = PathP (λ i → a₋₀ i ≡ a₋₁ i) a₀₋ a₁₋

refl : {x : A} → x ≡ x
refl {x = x} _ = x

postulate
  isEquiv : {A : Set ℓ} {B : Set ℓ'} → (A → B) → Set (ℓ ⊔ ℓ')

_≃_ : Set ℓ → Set ℓ' → Set (ℓ ⊔ ℓ')
A ≃ B = Σ (A → B) isEquiv

module _ {a₀₀ a₀₁ : A} {a₀₋ : a₀₀ ≡ a₀₁} {a₁₀ a₁₁ : A} {a₁₋ : a₁₀ ≡ a₁₁}
         {a₋₀ : a₀₀ ≡ a₁₀} {a₋₁ : a₀₁ ≡ a₁₁} where
  postulate flipSquareEquiv : Square a₀₋ a₁₋ a₋₀ a₋₁ ≃ Square a₋₀ a₋₁ a₀₋ a₁₋

module _ {f : A → B} (g : B → A) (ε : (b : B) → f (g b) ≡ b)
         (η : (a : A) → g (f a) ≡ a) (x : A) where
  t : ((λ i → f (η x i)) ≡ ε (f x)) ≃ Square refl refl (λ i → f (η x i)) (ε (f x))
  t = flipSquareEquiv {a₀₀ = f x}
