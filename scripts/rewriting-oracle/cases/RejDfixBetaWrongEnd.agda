{-# OPTIONS --cubical --rewriting --guarded #-}
-- dfix f i1 ↦ next (f (dfix f i0)) says nothing about dfix f i0: the i1
-- pattern must not match i0.
module RejDfixBetaWrongEnd where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primIMax to _∨_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Equality renaming (_≡_ to _≣_)
open import Agda.Builtin.Equality.Rewrite
module Prims where
  primitive
    primLockUniv : Set₁
open Prims renaming (primLockUniv to LockU) public
postulate
  Clock : Set
  Tick : Clock → LockU
▹_,_ : ∀ {l} → Clock → Set l → Set l
▹ k , A = (@tick t : Tick k) → A
next : ∀ {l} {k} {A : Set l} → A → ▹ k , A
next x _ = x
postulate
  dfix : ∀ {k} {l} {A : Set l} → (f : ▹ k , A → A) → I → ▹ k , A
  dfix-beta : ∀ {k} {l} {A : Set l} → (f : ▹ k , A → A) → dfix f i1 ≣ next (f (dfix f i0))
{-# REWRITE dfix-beta #-}
t : ∀ {k} {A : Set} (f : ▹ k , A → A) → dfix f i0 ≣ next (f (dfix f i0))
t f = refl
