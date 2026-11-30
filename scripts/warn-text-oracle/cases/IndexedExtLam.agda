{-# OPTIONS --cubical-compatible #-}
module IndexedExtLam where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

data Fin : Nat → Set where
  zero : {n : Nat} → Fin (suc n)
  suc  : {n : Nat} (i : Fin n) → Fin (suc n)

g : ∀ {n} → Fin (suc n) → Bool
g = λ { zero → true ; (suc i) → false }
