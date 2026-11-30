-- ragda-error: NotStrictlyPositive
-- The negative occurrence shows only after normalising under the
-- parameter.
module RejNormaliseUnderParams where

data ⊥ : Set where

Neg : Set → Set → Set
Neg A X = X → A

data T (A : Set) : Set where
  node : Neg A (T A) → T A
