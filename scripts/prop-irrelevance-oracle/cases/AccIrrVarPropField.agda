{-# OPTIONS --prop #-}
module AccIrrVarPropField where

open import Agda.Builtin.Nat

data Sq (A : Set) : Prop where
  sq : A → Sq A

record Pair : Set where
  constructor _,_
  field
    p : Sq Nat
    m : Nat

g : .(n : Nat) → Nat → Pair
g n k = sq n , k
