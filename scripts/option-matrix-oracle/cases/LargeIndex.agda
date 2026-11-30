module LargeIndex where

data Eq {A : Set₁} (x : A) : A → Set where
  refl : Eq x x
