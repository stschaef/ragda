{-# OPTIONS --no-occurrence-analysis #-}
module AccOffFunctionNotAtD where

open import Agda.Builtin.Nat
open import Agda.Builtin.Unit

data _×_ (A B : Set) : Set where
  _,_ : A → B → A × B

Vec : Set → Nat → Set
Vec A zero    = ⊤
Vec A (suc n) = A × Vec A n

-- D does not occur in an argument of Vec.
data D : Set where
  c : Vec Nat 3 → D → D
