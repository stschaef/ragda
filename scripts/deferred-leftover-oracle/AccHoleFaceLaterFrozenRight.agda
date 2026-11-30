{-# OPTIONS --cubical --allow-unsolved-metas #-}
-- As AccHoleFaceLaterFrozenWrong with `base`.  agda: accepts.
module AccHoleFaceLaterFrozenRight where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

data S¹ : Set where
  base north : S¹
  loop : base ≡ base

example : (p : S¹) → S¹
example base = base
example north = north
example (loop i) = {! !}

later : (i : I) → example (loop i) ≡ base
later i = λ _ → base
