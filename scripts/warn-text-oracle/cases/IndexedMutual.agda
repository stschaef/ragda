{-# OPTIONS --cubical-compatible #-}
module IndexedMutual where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

data Fin : Nat → Set where
  zero : {n : Nat} → Fin (suc n)
  suc  : {n : Nat} (i : Fin n) → Fin (suc n)

mutual
  ev : ∀ {n} → Fin (suc n) → Bool
  ev zero = true
  ev (suc i) = od' i

  od' : ∀ {n} → Fin n → Bool
  od' zero = false
  od' (suc i) = ev (suc i)

private
  module P (B : Set) where
    p : ∀ {n} → Fin (suc n) → Nat
    p zero = 0
    p (suc _) = 1

record R : Set₁ where
  field A : Set
  q : ∀ {n} → Fin (suc n) → Nat
  q zero = 0
  q (suc _) = 1
