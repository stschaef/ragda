{-# OPTIONS --cubical --allow-unsolved-metas #-}
-- A LATER declaration equates the hole with `north`.  The hole is frozen at
-- the end of its block, so nothing solves it: `?0 i = north` stays unsolved,
-- and agda accepts under the flag.  ragda: 86 (the later constraint is not a
-- face, so the open-meta termination exception does not apply).
module AccHoleFaceLaterFrozenWrong where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

data S¹ : Set where
  base north : S¹
  loop : base ≡ base

example : (p : S¹) → S¹
example base = base
example north = north
example (loop i) = {! !}

later : (i : I) → example (loop i) ≡ north
later i = λ _ → north
