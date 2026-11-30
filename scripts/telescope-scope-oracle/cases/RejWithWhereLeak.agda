module RejWithWhereLeak where

-- The `where` of a `with` clause is in scope for the `with` expressions,
-- not after the definition (agda: NotInScope g).
open import Agda.Builtin.Nat

f : Nat → Nat
f x with g x where
  g : Nat → Nat
  g n = suc n
f x | y = y

h : Nat → Nat
h = g
