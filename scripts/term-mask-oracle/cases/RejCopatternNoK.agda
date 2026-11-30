-- `~/agda/test/Fail/WithoutK-CopatternNonterminating.agda`: the same
-- non-termination, but the definition is by *copatterns*, so the mask for the
-- arguments that come *after* the projection slot is the one that matters.
--
-- This port has no `getDefType`, so `argument_masks_for_path` masks
-- everything from the projection slot onwards rather than following the
-- projection into its field type.  That rejects this file for a coarser
-- reason than upstream's, which is fine — the direction is what matters — but
-- it must still reject it, and that is what the case pins.
{-# OPTIONS --without-K #-}
module RejCopatternNoK where

open import Agda.Primitive using (Level; lsuc)

data ⊥ : Set where

data _≡_ {ℓ} {A : Set ℓ} (a : A) : A → Set ℓ where
  refl : a ≡ a

mutual
  data WOne : Set where
    wrap : FOne → WOne
  FOne : Set
  FOne = ⊥ → WOne

postulate iso : WOne ≡ FOne

record R : Set₁ where
  field bad : (X : Set) → WOne ≡ X → X → ⊥
open R

r : R
r .bad .WOne refl (wrap f) = r .bad FOne iso f
