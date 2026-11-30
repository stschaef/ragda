{-# OPTIONS --type-in-type #-}
module RejPos690 where

infix 4 _≡_

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

data ⊥ : Set where

-- The positivity check alone: no clauses at all, so nothing in this file
-- depends on the unifier.  Real agda 2.9.0 rejects it with
-- [NotStrictlyPositive].
data D : Set where
  abs : ∀ {E : Set} → D ≡ E → (E → ⊥) → D
