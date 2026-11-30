{-# OPTIONS --rewriting --two-level #-}
module AccSSetHead where
-- A rule whose head's type ends in SSet (Succeed/Issue5944, SST): not a
-- proposition, so the head rewrites (Reduce.hs:741 is Prop only).
open import Agda.Primitive
postulate
  X     : SSet
  x y   : X
  Eq    : X → X → SSet
  reflE : (a : X) → Eq a a
  g     : X → X
{-# BUILTIN REWRITE Eq #-}
postulate gx : Eq (g x) y
{-# REWRITE gx #-}
test : Eq (g x) y
test = reflE y
