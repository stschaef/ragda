{-# OPTIONS --rewriting #-}
module Main where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Lib

postulate g : Nat → Nat

record _×_ (A B : Set) : Set where
  constructor _,,_
  field
    p₁ : A
    p₂ : B

-- `?n =?= ?h y (g (f false y))`, ?n outside y.  f is a partial definition
-- of the imported module: `f false y` is stuck on a missing clause, so y is
-- not a rigid occurrence and the argument of ?h is not pruned.
ex : Σ Nat (λ n → ((y : Nat) → Σ (Nat → Nat) (λ h → n ≡ h (g (f false y)))) × (n ≡ 5))
ex = _ , ((λ y → _ , refl) ,, refl)
