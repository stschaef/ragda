module AccDuplicateRecordConstructor where

record R : Set₁ where
  constructor mk₁
  constructor mk₂
  field A : Set

x : Set → R
x = mk₁
