{-# OPTIONS --allow-unsolved-metas #-}
module RejNegativeWithMetaInData where

data E : Set where
  e : E
data D : Set where
  c : (D → E) → {!!} → D
