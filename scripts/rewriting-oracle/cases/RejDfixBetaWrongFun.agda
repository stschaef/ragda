{-# OPTIONS --cubical --rewriting --guarded #-}
-- dfix g i1 rewrites with g itself, abstracted back over the tick-function
-- variable: next (g (dfix g i0)), never next (h (dfix g i0)) for another h.
module RejDfixBetaWrongFun where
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
t : ∀ {k} {A : Set} (g h : ▹ k , A → A) → dfix g i1 ≣ next (h (dfix g i0))
t g h = refl
