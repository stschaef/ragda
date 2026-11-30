{-# OPTIONS --cubical #-}
module RejPatternInPathLambda where

open import Agda.Builtin.Cubical.Path

postulate
  A E : Set
  a : A

data C : Set where
  c : E → C

p : a ≡ a
p = λ (c e) → a
