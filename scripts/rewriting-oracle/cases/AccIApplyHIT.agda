{-# OPTIONS --cubical --rewriting #-}
-- A rule whose left-hand side eliminates a path constructor by an
-- interval variable: an IApply pattern (NonLinPattern.hs:73, NonLinMatch.hs:176).
module AccIApplyHIT where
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
t : (i : I) → rec (loop i) ≣ ab i
t i = refl
t2 : (i j : I) → rec (loop (i ∧ j)) ≣ ab (i ∧ j)
t2 i j = refl
