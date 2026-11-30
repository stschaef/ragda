-- Helper (not a row): a category record in agda-categories' shape, with a
-- module of renamed equivalence fields and a reasoning module with syntax.
module Smoke.Category where

open import Smoke.Base

record Category (o ℓ e : Level) : Set (suc (o ⊔ ℓ ⊔ e)) where
  infix  4 _≈_ _⇒_
  infixr 9 _∘_
  field
    Obj : Set o
    _⇒_ : Rel Obj ℓ
    _≈_ : ∀ {A B} → Rel (A ⇒ B) e
    id  : ∀ {A} → A ⇒ A
    _∘_ : ∀ {A B C} → B ⇒ C → A ⇒ B → A ⇒ C

  field
    assoc     : ∀ {A B C D} {f : A ⇒ B} {g : B ⇒ C} {h : C ⇒ D} → (h ∘ g) ∘ f ≈ h ∘ (g ∘ f)
    identityˡ : ∀ {A B} {f : A ⇒ B} → id ∘ f ≈ f
    identityʳ : ∀ {A B} {f : A ⇒ B} → f ∘ id ≈ f
    equiv     : ∀ {A B} → IsEquivalence (_≈_ {A} {B})
    ∘-resp-≈  : ∀ {A B C} {f h : B ⇒ C} {g i : A ⇒ B} → f ≈ h → g ≈ i → f ∘ g ≈ h ∘ i

  module Equiv {A B : Obj} = IsEquivalence (equiv {A} {B})
    renaming (refl′ to refl≈; sym′ to sym≈; trans′ to trans≈)

  open Equiv

  hom-setoid : ∀ {A B} → Setoid _ _
  hom-setoid {A} {B} = record
    { Carrier       = A ⇒ B
    ; _≈_           = _≈_
    ; isEquivalence = equiv
    }

  module HomReasoning {A B : Obj} where
    infix  1 begin_
    infixr 2 step-≈ step-≈˘ _≡⟨⟩_
    infix  3 _∎

    begin_ : {f g : A ⇒ B} → f ≈ g → f ≈ g
    begin p = p

    step-≈ : (f : A ⇒ B) {g h : A ⇒ B} → g ≈ h → f ≈ g → f ≈ h
    step-≈ _ q p = trans≈ p q

    step-≈˘ : (f : A ⇒ B) {g h : A ⇒ B} → g ≈ h → g ≈ f → f ≈ h
    step-≈˘ _ q p = trans≈ (sym≈ p) q

    _≡⟨⟩_ : (f : A ⇒ B) {g : A ⇒ B} → f ≈ g → f ≈ g
    _ ≡⟨⟩ p = p

    _∎ : (f : A ⇒ B) → f ≈ f
    _ ∎ = refl≈

    syntax step-≈  f q p = f ≈⟨ p ⟩ q
    syntax step-≈˘ f q p = f ≈˘⟨ p ⟩ q

  infixr 4 _⟩∘⟨_ refl⟩∘⟨_
  infixl 5 _⟩∘⟨refl

  _⟩∘⟨_ : ∀ {A B C} {f h : B ⇒ C} {g i : A ⇒ B} → f ≈ h → g ≈ i → f ∘ g ≈ h ∘ i
  _⟩∘⟨_ = ∘-resp-≈

  refl⟩∘⟨_ : ∀ {A B C} {f : B ⇒ C} {g i : A ⇒ B} → g ≈ i → f ∘ g ≈ f ∘ i
  refl⟩∘⟨_ = ∘-resp-≈ refl≈

  _⟩∘⟨refl : ∀ {A B C} {f h : B ⇒ C} {g : A ⇒ B} → f ≈ h → f ∘ g ≈ h ∘ g
  _⟩∘⟨refl p = ∘-resp-≈ p refl≈

  op : Category o ℓ e
  op = record
    { Obj       = Obj
    ; _⇒_       = λ A B → B ⇒ A
    ; _≈_       = _≈_
    ; id        = id
    ; _∘_       = λ f g → g ∘ f
    ; assoc     = sym≈ assoc
    ; identityˡ = identityʳ
    ; identityʳ = identityˡ
    ; equiv     = equiv
    ; ∘-resp-≈  = λ p q → ∘-resp-≈ q p
    }

-- The category of sets and functions at one level.
Sets : ∀ o → Category (suc o) o o
Sets o = record
  { Obj       = Set o
  ; _⇒_       = λ A B → A → B
  ; _≈_       = λ f g → ∀ x → f x ≡ g x
  ; id        = λ x → x
  ; _∘_       = λ f g x → f (g x)
  ; assoc     = λ _ → refl
  ; identityˡ = λ _ → refl
  ; identityʳ = λ _ → refl
  ; equiv     = record
    { refl′  = λ _ → refl
    ; sym′   = λ p x → sym (p x)
    ; trans′ = λ p q x → trans (p x) (q x)
    }
  ; ∘-resp-≈  = λ {_} {_} {_} {f} {h} {g} {i} p q x → trans (cong f (q x)) (p (i x))
  }
