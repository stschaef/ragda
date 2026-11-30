{-# OPTIONS --rewriting --two-level #-}
module RejSSetHeadWrongValue where
-- AccSSetHead's rule gives y, not x.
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
test : Eq (g x) x
test = reflE x
