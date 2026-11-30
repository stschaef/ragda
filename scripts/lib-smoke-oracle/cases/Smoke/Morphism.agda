-- Helper (not a row): Categories.Morphism's shape.  A module parameterised
-- by a category, opened; an import that renames a record field and a
-- constructor; then record expressions naming the fields as DEFINED.  This is
-- the idiom cc4c7221 broke.
open import Smoke.Category

module Smoke.Morphism {o ℓ e} (𝒞 : Category o ℓ e) where

open import Smoke.Base
  renaming (1+_ to nsuc; isEquivalence to isEquiv)

open Setoid using () renaming (_≈_ to _≋_)
open Category 𝒞
open Equiv

private
  variable
    A B C : Obj

-- The renamed spellings are used before any record expression below names
-- the fields.
hom-equiv : IsEquivalence (_≈_ {A} {B})
hom-equiv {A} {B} = isEquiv (hom-setoid {A} {B})

hom-rel : Rel (A ⇒ B) e
hom-rel {A} {B} = _≋_ (hom-setoid {A} {B})

Mono : ∀ (f : A ⇒ B) → Set (o ⊔ ℓ ⊔ e)
Mono {A = A} f = ∀ {C} → (g₁ g₂ : C ⇒ A) → f ∘ g₁ ≈ f ∘ g₂ → g₁ ≈ g₂

record Iso (from : A ⇒ B) (to : B ⇒ A) : Set e where
  field
    isoˡ : to ∘ from ≈ id
    isoʳ : from ∘ to ≈ id

infix 4 _≅_
record _≅_ (A B : Obj) : Set (ℓ ⊔ e) where
  field
    from : A ⇒ B
    to   : B ⇒ A
    iso  : Iso from to

  open Iso iso public

≅-refl : A ≅ A
≅-refl = record
  { from = id
  ; to   = id
  ; iso  = record { isoˡ = identityˡ ; isoʳ = identityˡ }
  }

≅-sym : A ≅ B → B ≅ A
≅-sym A≅B = record
  { from = to
  ; to   = from
  ; iso  = record { isoˡ = isoʳ ; isoʳ = isoˡ }
  }
  where open _≅_ A≅B

≅-trans : A ≅ B → B ≅ C → A ≅ C
≅-trans A≅B B≅C = record
  { from = from B≅C ∘ from A≅B
  ; to   = to A≅B ∘ to B≅C
  ; iso  = record
    { isoˡ = begin
        (to A≅B ∘ to B≅C) ∘ from B≅C ∘ from A≅B ≈⟨ assoc ⟩
        to A≅B ∘ to B≅C ∘ from B≅C ∘ from A≅B   ≈˘⟨ refl⟩∘⟨ assoc ⟩
        to A≅B ∘ (to B≅C ∘ from B≅C) ∘ from A≅B ≈⟨ refl⟩∘⟨ isoˡ B≅C ⟩∘⟨refl ⟩
        to A≅B ∘ id ∘ from A≅B                  ≈⟨ refl⟩∘⟨ identityˡ ⟩
        to A≅B ∘ from A≅B                       ≈⟨ isoˡ A≅B ⟩
        id                                      ∎
    ; isoʳ = begin
        (from B≅C ∘ from A≅B) ∘ to A≅B ∘ to B≅C ≈⟨ assoc ⟩
        from B≅C ∘ from A≅B ∘ to A≅B ∘ to B≅C   ≈˘⟨ refl⟩∘⟨ assoc ⟩
        from B≅C ∘ (from A≅B ∘ to A≅B) ∘ to B≅C ≈⟨ refl⟩∘⟨ isoʳ A≅B ⟩∘⟨refl ⟩
        from B≅C ∘ id ∘ to B≅C                  ≈⟨ refl⟩∘⟨ identityˡ ⟩
        from B≅C ∘ to B≅C                       ≈⟨ isoʳ B≅C ⟩
        id                                      ∎
    }
  }
  where open _≅_
        open HomReasoning

≅-isEquivalence : IsEquivalence _≅_
≅-isEquivalence = record
  { refl′  = ≅-refl
  ; sym′   = ≅-sym
  ; trans′ = ≅-trans
  }

-- `isEquivalence` was renamed to `isEquiv` above and is used under the new
-- spelling here; the record expression below must still name the field as
-- the record defines it.
≅-setoid : Setoid _ _
≅-setoid = record
  { Carrier       = Obj
  ; _≈_           = _≅_
  ; isEquivalence = ≅-isEquivalence
  }

≅-equiv′ : IsEquivalence _≅_
≅-equiv′ = isEquiv ≅-setoid

≅-rel : Rel Obj _
≅-rel = _≋_ ≅-setoid

≅-rel-refl : ≅-rel A A
≅-rel-refl = ≅-refl

two : ℕ
two = nsuc (nsuc zero)
