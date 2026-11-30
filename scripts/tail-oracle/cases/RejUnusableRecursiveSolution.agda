{-# OPTIONS --guardedness #-}
module RejUnusableRecursiveSolution where

open import Agda.Builtin.Coinduction
open import Agda.Builtin.Equality

data RUnit : Set where
  runit : ∞ RUnit → RUnit

j : (u : RUnit) → u ≡ runit (♯ u) → Set
j u ()
