{-# OPTIONS --allow-unsolved-metas #-}
module AccMetaInDataOnly where

data D : Set where
  c : D → D
data E : D → Set where
  e : E {!!}
