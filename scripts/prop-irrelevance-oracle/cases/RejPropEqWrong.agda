{-# OPTIONS --prop #-}
-- A DontCare-wrapped Prop argument does not make unequal relevant parts equal.
module RejPropEqWrong where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data Sq (A : Set) : Prop where
  sq : A → Sq A

record Pair : Set where
  constructor _,_
  field
    p : Sq Nat
    m : Nat

t : (n k : Nat) → (sq n , n) ≡ (sq k , k)
t n k = refl
