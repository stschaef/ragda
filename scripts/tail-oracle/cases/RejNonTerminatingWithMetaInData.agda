{-# OPTIONS --allow-unsolved-metas #-}
module RejNonTerminatingWithMetaInData where

data D : Set where
  c : D → D
data E : D → Set where
  e : E {!!}

f : D → D
f x = f x
