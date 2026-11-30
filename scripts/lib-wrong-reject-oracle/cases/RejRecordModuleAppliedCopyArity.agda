module RejRecordModuleAppliedCopyArity where

open import Agda.Primitive

record IsEquivalence {a ℓ} {A : Set a} (_≈_ : A → A → Set ℓ) : Set (a ⊔ ℓ) where
  field
    refl  : ∀ {x} → x ≈ x
    sym   : ∀ {x y} → x ≈ y → y ≈ x

record Category (o ℓ e : Level) : Set (lsuc (o ⊔ ℓ ⊔ e)) where
  field
    Obj : Set o
    _⇒_ : Obj → Obj → Set ℓ
    _≈_ : ∀ {A B} → (A ⇒ B) → (A ⇒ B) → Set e
    equiv : ∀ {A B} → IsEquivalence (_≈_ {A} {B})

  module Equiv {A B : Obj} = IsEquivalence (equiv {A} {B})

module Use {o ℓ e} (C : Category o ℓ e) where
  private
    module CE = Category.Equiv C C
  open Category C

  r : ∀ {A B} {f : A ⇒ B} → f ≈ f
  r = CE.refl
