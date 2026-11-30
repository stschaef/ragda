{-# OPTIONS --cubical #-}
module AUPrelude where

open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma

Path : ∀ {ℓ} (A : Set ℓ) → A → A → Set ℓ
Path A = PathP (λ _ → A)

refl : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
refl {x = x} = λ _ → x

ap : ∀ {a b} {A : Set a} {B : A → Set b} (f : (x : A) → B x) {x y : A}
   → (p : x ≡ y) → PathP (λ i → B (p i)) (f x) (f y)
ap f p i = f (p i)

_∘_ : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c} → (B → C) → (A → B) → A → C
(f ∘ g) x = f (g x)

record is-contr {ℓ} (A : Set ℓ) : Set ℓ where
  constructor contr
  field
    centre : A
    paths  : (x : A) → centre ≡ x
open is-contr public

fibre : ∀ {a b} {A : Set a} {B : Set b} → (A → B) → B → Set (a ⊔ b)
fibre {A = A} f y = Σ A λ x → f x ≡ y

record is-equiv {a b} {A : Set a} {B : Set b} (f : A → B) : Set (a ⊔ b) where
  no-eta-equality
  field
    is-eqv : (y : B) → is-contr (fibre f y)
open is-equiv public

_≃_ : ∀ {a b} → Set a → Set b → Set (a ⊔ b)
A ≃ B = Σ (A → B) is-equiv

strict-fibres : ∀ {ℓ ℓ'} {A : Set ℓ} {B : Set ℓ'} {f : A → B} (g : B → A) (b : B)
  → Σ (fibre f (f (g b))) λ t →
    ((t' : fibre f b) → Path (fibre f (f (g b))) t
                          (g (f (t' .fst)) , ap (f ∘ g) (t' .snd)))
strict-fibres {f = f} g b .fst = (g b , refl)
strict-fibres {f = f} g b .snd (a , p) i = (g (p (~ i)) , λ j → f (g (p (~ i ∨ j))))

