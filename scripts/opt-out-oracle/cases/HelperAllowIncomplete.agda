{-# OPTIONS --allow-incomplete-matches #-}
module HelperAllowIncomplete where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
h : Nat → Nat
h zero = zero
data Unit : Set where
  tt : Unit
H : Bool → Set
H true = Unit
