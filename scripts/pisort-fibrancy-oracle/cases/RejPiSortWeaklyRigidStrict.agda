{-# OPTIONS --cubical --two-level #-}
module RejPiSortWeaklyRigidStrict where

open import Agda.Primitive
open import Agda.Builtin.Nat

-- AccPiSortWeaklyRigid with a strict codomain: the sort is `SSetω`, not
-- cofibrant, so the split on `n` is a SortOfSplitVarError.
f : (n : Nat) {ℓ : Nat → Level} (P : (i : Nat) → SSet (ℓ i)) → Nat
f zero    P = 0
f (suc n) P = 1
