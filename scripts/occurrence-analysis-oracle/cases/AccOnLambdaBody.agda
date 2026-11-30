{-# OPTIONS --occurrence-analysis #-}
module AccOnLambdaBody where

Id : Set → Set
Id = λ A → A

data D : Set where
  c : Id D → D

