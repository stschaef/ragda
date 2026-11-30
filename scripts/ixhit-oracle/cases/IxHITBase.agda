{-# OPTIONS --cubical #-}
-- Shared fixture for scripts/ixhit-oracle.sh: the free category on a graph
-- as an indexed higher inductive type, the shape of cubical's
-- Cubical.Categories.Instances.Free.Category.Base (path constructors for
-- the laws, and an isSet squash).
module IxHITBase where
open import Agda.Primitive public
open import Agda.Primitive.Cubical public
  renaming (primTransp to transp; primHComp to hcomp; primIMax to _∨_; primIMin to _∧_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path public
open import Agda.Builtin.Nat public
open import Agda.Builtin.Bool public

isSet : ∀ {ℓ} → Set ℓ → Set ℓ
isSet A = (x y : A) (p q : x ≡ y) → p ≡ q

module Free {V : Set} (E : V → V → Set) where
  data Exp : V → V → Set where
    ↑_      : ∀ {A B} → E A B → Exp A B
    idₑ     : ∀ {A} → Exp A A
    _⋆ₑ_    : ∀ {A B C} → Exp A B → Exp B C → Exp A C
    ⋆ₑIdL   : ∀ {A B} (e : Exp A B) → idₑ ⋆ₑ e ≡ e
    ⋆ₑIdR   : ∀ {A B} (e : Exp A B) → e ⋆ₑ idₑ ≡ e
    ⋆ₑAssoc : ∀ {A B C D} (e : Exp A B) (f : Exp B C) (g : Exp C D)
            → (e ⋆ₑ f) ⋆ₑ g ≡ e ⋆ₑ (f ⋆ₑ g)
    isSetExp : ∀ {A B} → isSet (Exp A B)
