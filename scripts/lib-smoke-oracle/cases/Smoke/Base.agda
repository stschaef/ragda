-- Helper (not a row): the prelude the other Smoke modules share, in the
-- standard library's shape: re-exports under new spellings, universe
-- polymorphism, records opened with `public`.
module Smoke.Base where

open import Agda.Primitive public
  using (Level; _⊔_)
  renaming (lzero to 0ℓ; lsuc to suc)
open import Agda.Builtin.Equality public
open import Agda.Builtin.Nat public
  using (zero)
  renaming (Nat to ℕ; suc to 1+_; _+_ to _+ℕ_; _*_ to _*ℕ_)
open import Agda.Builtin.Bool public
open import Agda.Builtin.List public
open import Agda.Builtin.Sigma public
  renaming (fst to proj₁; snd to proj₂)
open import Agda.Builtin.Unit public

private
  variable
    a b c ℓ ℓ₁ ℓ₂ : Level
    A : Set a
    B : Set b
    C : Set c

infixr 2 _×_
_×_ : Set a → Set b → Set (a ⊔ b)
A × B = Σ A λ _ → B

data ⊥ : Set where

data Maybe (A : Set a) : Set a where
  nothing : Maybe A
  just    : A → Maybe A

infixr 9 _∘′_
_∘′_ : (B → C) → (A → B) → A → C
(f ∘′ g) x = f (g x)

sym : {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

subst : (P : A → Set ℓ) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

Rel : Set a → (ℓ : Level) → Set (a ⊔ suc ℓ)
Rel A ℓ = A → A → Set ℓ

record IsEquivalence {A : Set a} (_≈_ : Rel A ℓ) : Set (a ⊔ ℓ) where
  field
    refl′  : ∀ {x} → x ≈ x
    sym′   : ∀ {x y} → x ≈ y → y ≈ x
    trans′ : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z

record Setoid c ℓ : Set (suc (c ⊔ ℓ)) where
  infix 4 _≈_
  field
    Carrier       : Set c
    _≈_           : Rel Carrier ℓ
    isEquivalence : IsEquivalence _≈_

  open IsEquivalence isEquivalence public

≡-isEquivalence : IsEquivalence (_≡_ {A = A})
≡-isEquivalence = record { refl′ = refl ; sym′ = sym ; trans′ = trans }

≡-setoid : Set a → Setoid a a
≡-setoid A = record { Carrier = A ; _≈_ = _≡_ ; isEquivalence = ≡-isEquivalence }

-- As a library's bundle module does: the field as a top-level projection.
open Setoid public using (isEquivalence)
