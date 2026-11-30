{-# OPTIONS --cubical-compatible #-}
module RejCovIxMissing where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data Vec (A : Set) : Nat → Set where
  [] : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)
-- ... and a missing constructor case is still reported
map : ∀ {A B n} → (A → B) → Vec A n → Vec B n
map f [] = []
