{-# OPTIONS --cubical --allow-unsolved-metas #-}
-- A hole in a HIT clause: checkIApplyConfluence_ leaves `?0 i0 = base` and
-- `?0 i1 = base`, which agda postpones for good.  agda: accepts.
module AccHoleHitBoundary where
open import Agda.Builtin.Cubical.Path

data S¹ : Set where
  base : S¹
  loop : base ≡ base

example : (p : S¹) → S¹
example base = base
example (loop i) = {! !}
