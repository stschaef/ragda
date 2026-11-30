module Musical where

open import Agda.Builtin.Coinduction

data Stream (A : Set) : Set where
  _∷_ : A → ∞ (Stream A) → Stream A

repeat : {A : Set} → A → Stream A
repeat a = a ∷ ♯ repeat a
