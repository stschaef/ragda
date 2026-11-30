{-# OPTIONS --rewriting --prop #-}
-- F (g a) ↦ U at a Prop position matched against a meta: upstream's
-- maybeBlock blocks on the meta even when irrelevant (NonLinMatch.hs:295),
-- so F _m is postponed and the meta stays unsolved.  ragda used to treat
-- the irrelevant position as matched; both reject either way (no wrong
-- accept found), this row guards the shape.
module RejPropMetaBlocks2 where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  N : Set
  a : N
  P : Prop
  p0 : P
  g : N → P
  U : Set
  F : P → Set
  r : F (g a) ≡ U
{-# REWRITE r #-}
t : F _ ≡ F p0
t = refl
