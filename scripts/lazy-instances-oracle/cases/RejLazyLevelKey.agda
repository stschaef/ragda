{-# OPTIONS --experimental-lazy-instances #-}
-- A level expression in an instance head (`o ⊔ ℓ ⊔ ℓp ⊔ κ`) is a `Level` after
-- reduction, a FlexK in the discrimination tree (DiscrimTree.hs:195-197), so a
-- goal whose level there is a meta does not "overlap" and is not postponed on
-- that meta: the signature's instance is solved before the clause is checked,
-- and `lifts` gets its two hidden arguments.  1lab Cat.Morphism.Strong.Mono.
module RejLazyLevelKey where
open import Agda.Primitive

record Precategory (o ℓ : Level) : Set (lsuc (o ⊔ ℓ)) where
  field
    Ob  : Set o
    Hom : Ob → Ob → Set ℓ

record Arrows {o ℓ} (C : Precategory o ℓ) (κ : Level) : Set (o ⊔ ℓ ⊔ lsuc κ) where
  no-eta-equality
  field
    arrows : ∀ {x y} → Precategory.Hom C x y → Set κ
open Arrows

private module Impl {o ℓ} {C : Precategory o ℓ} where
  open Precategory C
  record Lifts-against {ℓl ℓr} (L : Set ℓl) (R : Set ℓr) (ℓp : Level) : Set (ℓl ⊔ ℓr ⊔ lsuc ℓp) where
    field
      lifts-prop : L → R → Set ℓp
  open Lifts-against

  Lifts : ∀ {ℓl ℓr ℓp} {L : Set ℓl} {R : Set ℓr} → L → R → ⦃ _ : Lifts-against L R ℓp ⦄ → Set _
  Lifts l r ⦃ Lifts ⦄ = Lifts .lifts-prop l r

  instance
    Lifts-against-hom-hom : ∀ {a b x y} → Lifts-against (Hom a b) (Hom x y) ℓ
    Lifts-against-hom-hom {a} {b} {x} {y} .lifts-prop f g = (u : Hom a x) → Hom b x

    Lifts-against-ob-hom : ∀ {x y} → Lifts-against Ob (Hom x y) ℓ
    Lifts-against-ob-hom {x} {y} .lifts-prop a f = (u : Hom a y) → Hom a x

    Lifts-against-arrows-left
      : ∀ {ℓr ℓp κ} {R : Set ℓr}
      → ⦃ _ : ∀ {a b} → Lifts-against (Hom a b) R ℓp ⦄
      → Lifts-against (Arrows C κ) R (o ⊔ ℓ ⊔ ℓp ⊔ κ)
    Lifts-against-arrows-left .lifts-prop L r = ∀ {a b} → (f : Hom a b) → arrows L f → Lifts f r

    Lifts-against-arrows-right
      : ∀ {ℓl ℓp κ} {L : Set ℓl}
      → ⦃ _ : ∀ {x y} → Lifts-against L (Hom x y) ℓp ⦄
      → Lifts-against L (Arrows C κ) (o ⊔ ℓ ⊔ ℓp ⊔ κ)
    Lifts-against-arrows-right .lifts-prop l R = ∀ {x y} → (f : Hom x y) → arrows R f → Lifts l f
    {-# INCOHERENT Lifts-against-arrows-right #-}

open Impl hiding (Lifts) public
module _ {o ℓ} (C : Precategory o ℓ) where open Impl {C = C} using (Lifts) public

module A {o ℓ} (C : Precategory o ℓ) where
  open Precategory C
  private variable
    a b : Ob
    f : Hom a b
  postulate
    Epis Monos : Arrows C (o ⊔ ℓ)
    P    : Hom a b → Set
    use  : ∀ {κ} (L : Arrows C κ) → P f → Lifts C L f → Ob

module B {o ℓ} (C : Precategory o ℓ) where
  open Precategory C
  open A C
  test : ∀ {c d} {f : Hom c d} → P f → Lifts C Epis f → Ob
  test p lifts = use Monos p lifts
