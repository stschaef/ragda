module AccPositivityInside where

abstract
  F : Set → Set
  F A = A

  data D : Set where
    c : F D → D
