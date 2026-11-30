{-# OPTIONS --type-in-type #-}
module RejPosIx1 where

data ⊥ : Set where

-- `A` is a parameter that `rfl`'s target uses as an *index*, so `A` occurs
-- `Mixed` in `Eq` and nothing may be strictly positive in it.
data Eq (A : Set) : Set → Set where
  rfl : Eq A A

-- Real agda 2.9.0: [NotStrictlyPositive], `D` occurs in the first argument
-- of `Eq`.  No clauses anywhere in this file, so the unifier is not involved.
data D : Set where
  abs : Eq D ⊥ → D
