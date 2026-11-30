-- Helper for nested-import-oracle: a data type, a value and an instance.
module NestedImport.Lib where

data D : Set where
  d : D

x : D
x = d

instance
  i : D
  i = d
