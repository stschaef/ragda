module RejTooManyArgumentsToSort where

open import Agda.Primitive

-- `inferLeveledSort`: a second argument to `Set` is TooManyArgumentsToSort,
-- in errorWarnings (Rules/Application.hs:1638).
X : Set₁
X = Set lzero lzero
