{-# OPTIONS --rewriting --local-confluence-check #-}
-- A hole at a level atom (g in lsuc g) and the unification of levels
-- under onlyReduceTypes: levelView and equalLevel's normalise reduce as
-- terms (Level.hs:153, Conversion.hs:1686), Fail/Issue3817's shape.
module RejLocalLevelSub where
open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  A : Set
  a b : A
  f : Level → A
  g h : Level
  f-g : f (lsuc g) ≡ a
  f-h : f (lsuc h) ≡ b
  g-h : g ≡ h
{-# REWRITE f-g f-h g-h #-}
