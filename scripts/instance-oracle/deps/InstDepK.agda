-- Imported by the cross-module INCOHERENT order rows: a class with no
-- instance of its own.
module InstDepK where

data B4 : Set where
  yes no : B4

data K2 : Set where
  k2 : B4 -> K2

pick2 : {{_ : K2}} -> B4
pick2 {{k2 b}} = b
