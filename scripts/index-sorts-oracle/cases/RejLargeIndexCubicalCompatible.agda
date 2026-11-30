{-# OPTIONS --cubical-compatible #-}
-- tag: NotLeqSort
-- --cubical-compatible sets --without-K by default (cubicalCompatibleFlag,
-- Interaction/Options/Base.hs:1208).
module RejLargeIndexCubicalCompatible where

data ⊤ : Set where
  tt : ⊤

data IsTop : Set → Set where
  yes : IsTop ⊤
