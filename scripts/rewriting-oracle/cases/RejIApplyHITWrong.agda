{-# OPTIONS --cubical --rewriting #-}
-- The twin of AccIApplyHIT where the use claims the wrong endpoint.

module RejIApplyHITWrong where
open import Agda.Primitive.Cubical renaming (primIMin to _∧_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Equality renaming (_≡_ to _≣_)
open import Agda.Builtin.Equality.Rewrite
postulate
  A : Set
  a b : A
  ab : a ≡ b
data S : Set where
  base : S
  loop : base ≡ base
postulate
  rec : S → A
  rec-base : rec base ≣ a
  rec-loop : (i : I) → rec (loop i) ≣ ab i
{-# REWRITE rec-base rec-loop #-}
t : (i : I) → rec (loop i) ≣ ab i0
t i = refl


