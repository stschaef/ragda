{-# OPTIONS --rewriting #-}
-- H l (Set l) ↦ U: Set l is PSort (PUniv UType (PVar l)), non-linear with
-- the first argument; the level is matched at the builtin Level type.
module AccSortPatternLevelVar where
open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  U : Set
  H : (l : Level) → Set (lsuc l) → Set
  r : (l : Level) → H l (Set l) ≡ U
{-# REWRITE r #-}
t : H lzero Set ≡ U
t = refl
t' : H (lsuc lzero) Set₁ ≡ U
t' = refl
