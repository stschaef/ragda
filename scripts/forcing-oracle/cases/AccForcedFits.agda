-- RejForcedTooBig's sibling: with the data type in Set₁ the forced `A`
-- fits, and the constructor is accepted.
module AccForcedFits where

data D : Set → Set₁ where
  c : (A : Set) → D A
