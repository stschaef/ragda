{-# OPTIONS --cubical #-}
module AccPathLambda where

open import Agda.Builtin.Cubical.Path

postulate
  A : Set
  a : A

p : a ≡ a
p = λ i → a
