{-# OPTIONS --cubical --allow-unsolved-metas #-}
-- A sibling of the same mutual block solves the hole (`?0 := λ i → north`)
-- before its faces exist; checkIApplyConfluence_ then finds north ≠ base.
-- agda: [UnequalTerms].
module RejHoleFaceSolvedInBlock where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

data S¹ : Set where
  base north : S¹
  loop : base ≡ base

mutual
  example : (p : S¹) → S¹
  example base = base
  example north = north
  example (loop i) = {! !}

  later : (i : I) → example (loop i) ≡ north
  later i = λ _ → north
