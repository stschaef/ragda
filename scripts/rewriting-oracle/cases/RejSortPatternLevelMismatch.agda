{-# OPTIONS --rewriting #-}
-- K l l (Set l) (Set l) ↦ U is non-linear in the level l: on
-- K lzero (lsuc lzero) Set Set₁ the second level differs (tellSub at the
-- Level type), so the rule does not fire.
module RejSortPatternLevelMismatch where
open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  U : Set
  K : (l m : Level) → Set (lsuc l) → Set (lsuc m) → Set
  r : (l : Level) → K l l (Set l) (Set l) ≡ U
{-# REWRITE r #-}
t : K lzero (lsuc lzero) Set Set₁ ≡ U
t = refl
