{-# OPTIONS --rewriting #-}
module Main where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Lib

postulate g : Nat → Nat
postulate k : Bool → Nat → Nat

record _×_ (A B : Set) : Set where
  constructor _,,_
  field
    p₁ : A
    p₂ : B

-- The twin of Rej2 with a postulate where it has the partial f: `k false y`
-- is neutral, y occurs rigidly, the argument of ?h is pruned and ?n is solved.
ex : Σ Nat (λ n → ((y : Nat) → Σ (Nat → Nat) (λ h → n ≡ h (g (k false y)))) × (n ≡ 5))
ex = _ , ((λ y → _ , refl) ,, refl)

-- The covered case of the imported partial function computes.
ex2 : f true 3 ≡ 3
ex2 = refl
