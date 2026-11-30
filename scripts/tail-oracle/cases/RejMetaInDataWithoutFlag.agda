module RejMetaInDataWithoutFlag where

data D : Set where
  c : D → D
data E : D → Set where
  e : E _
