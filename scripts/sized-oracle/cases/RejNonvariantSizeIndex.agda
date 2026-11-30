{-# OPTIONS --sized-types #-}
module RejNonvariantSizeIndex where

open import Agda.Builtin.Size

-- sizePolarity makes D's size index covariant; without it the index is
-- Nonvariant and the unsolvable ∞ ≤ i ⊔ˢ j is never asked (Fail/Issue2774).
data D : Size → Set where
postulate
  f : (i : Size) → D i
data P : (i : Size) → D i → Set where
  c : (i j : Size) → P (i ⊔ˢ j) (f _)
