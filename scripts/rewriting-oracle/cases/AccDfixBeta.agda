{-# OPTIONS --cubical --rewriting --guarded #-}
-- cubical-categorical-logic's only rule (Guarded/Later/Base.agda):
-- dfix f i1 ↦ next (f (dfix f i0)), with f : ▹ k , A → A a pattern lambda
-- over a tick-binding function type.
module AccDfixBeta where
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
pfix : ∀ {k} {l} {A : Set l} → (f : ▹ k , A → A) → dfix f i0 ≡ next (f (dfix f i0))
pfix f i = dfix f i
t : ∀ {k} {A : Set} (f : ▹ k , A → A) → dfix f i1 ≣ next (f (dfix f i0))
t f = refl
