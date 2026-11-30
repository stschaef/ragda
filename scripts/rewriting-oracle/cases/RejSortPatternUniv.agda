{-# OPTIONS --rewriting --prop #-}
-- H l (Set l) ↦ U must not fire on H lzero Prop: PUniv UType does not
-- match the universe UProp (NonLinMatch.hs:225, u == u').
module RejSortPatternUniv where
open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  U : Set
  H : (l : Level) → Set (lsuc l) → Set
  r : (l : Level) → H l (Set l) ≡ U
{-# REWRITE r #-}
t : H lzero Prop ≡ U
t = refl
