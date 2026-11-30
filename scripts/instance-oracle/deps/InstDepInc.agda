-- Imported by the cross-module INCOHERENT rows: a class and one incoherent
-- instance of it answering `yes`.
module InstDepInc where

data B3 : Set where
  yes no : B3

data K : Set where
  k : B3 -> K

instance
  kyes : K
  kyes = k yes
  {-# INCOHERENT kyes #-}

pick : {{_ : K}} -> B3
pick {{k b}} = b
