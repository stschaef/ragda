{-# OPTIONS --prop #-}
-- checkExpr's irrelevantIfProp (Rules/Term.hs:1514): a term of a Prop type
-- is checked with the irrelevant variables usable.
module AccIrrVarInProp where

open import Agda.Builtin.Nat

postulate P : Prop

record Box (X : Prop) : Set where
  constructor box
  field unbox : X

data Sq (A : Set) : Prop where
  sq : A → Sq A

f : .(x : P) → P
f x = x

h : .(x : P) → Box P
h x = box x

k : .(n : Nat) → Sq Nat
k n = sq n

l : .(n : Nat) → Box (Sq Nat)
l n = box (sq (suc n))
