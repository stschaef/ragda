{-# OPTIONS --no-import-sorts #-}
module AccRenamedSortSuffix where

open import Agda.Primitive renaming (Set to Type)

X : Type₁
X = Type

Y : Type₂
Y = Type₁
