{-# OPTIONS --rewriting #-}
-- K l l (Set l) (Set l) ↦ U fires when all four levels agree.
module AccSortPatternLevelNonLinear where
open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  U : Set
  K : (l m : Level) → Set (lsuc l) → Set (lsuc m) → Set
  r : (l : Level) → K l l (Set l) (Set l) ≡ U
{-# REWRITE r #-}
t : K (lsuc lzero) (lsuc lzero) Set₁ Set₁ ≡ U
t = refl
