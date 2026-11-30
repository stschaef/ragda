{-# OPTIONS --prop #-}
-- A record with a Prop field and a Set field is not a Prop: the irrelevant
-- variable may go into the Prop field only.
module RejIrrVarSetField where

open import Agda.Builtin.Nat

data Sq (A : Set) : Prop where
  sq : A → Sq A

record Pair : Set where
  constructor _,_
  field
    p : Sq Nat
    m : Nat

g : .(n : Nat) → Pair
g n = sq n , n
