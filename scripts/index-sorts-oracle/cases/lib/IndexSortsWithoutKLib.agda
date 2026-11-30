{-# OPTIONS --without-K #-}
module IndexSortsWithoutKLib where

data ⊤ : Set where
  tt : ⊤

data IsTop : Set → Set where
  yes : IsTop ⊤
