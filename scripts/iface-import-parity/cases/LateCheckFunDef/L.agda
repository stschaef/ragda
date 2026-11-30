{-# OPTIONS --cubical #-}
module L where

open import Agda.Primitive public
open import Agda.Primitive.Cubical public renaming (primIMin to _∧_)
open import Agda.Builtin.Cubical.Path public
open import Agda.Builtin.Sigma public

cong : ∀ {ℓ ℓ'} {A : Set ℓ} {B : A → Set ℓ'} {x y : A}
       (f : (a : A) → B a) (p : x ≡ y) → PathP (λ i → B (p i)) (f x) (f y)
cong f p i = f (p i)

isSet : ∀ {ℓ} → Set ℓ → Set ℓ
isSet A = (x y : A) (p q : x ≡ y) → p ≡ q

-- A no-eta record, as Cubical.Foundations.Isomorphism's `Iso`.
record Iso {ℓ ℓ'} (A : Set ℓ) (B : Set ℓ') : Set (ℓ ⊔ ℓ') where
  no-eta-equality
  constructor iso
  field
    fun : A → B
    inv : B → A
