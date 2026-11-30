-- A module made by applying a record module to its record *value*
-- (`module Equiv {A B} = IsEquivalence (equiv {A} {B})` inside a record, then
-- `module CE = Category.Equiv C`) is no record module: copyDef keeps a
-- projection proper only while the record argument is a variable, so its
-- copied fields are plain functions.  ragda's record-section assertion read
-- the copied record's recPars + 1 as that module's section and refused
-- (agda-categories, 152 modules: "module application at a record module").
module AccRecordModuleAppliedCopy where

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
    module CE = Category.Equiv C
  open Category C

  r : ∀ {A B} {f : A ⇒ B} → f ≈ f
  r = CE.refl
