module RejPositivityLeak where

-- `F` is the identity inside the block, but outside it its argument
-- occurrence is unknown (Mixed), so D is not strictly positive.
abstract
  F : Set → Set
  F A = A

data D : Set where
  c : F D → D
