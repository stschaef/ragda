{-# OPTIONS --no-occurrence-analysis #-}
module AccOffLambdaBody where

Id : Set → Set
Id = λ A → A

data D : Set where
  c : Id D → D

