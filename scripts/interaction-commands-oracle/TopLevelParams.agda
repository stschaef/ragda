-- Top-level commands in a parameterised top-level module (atTopLevel's
-- addContext gamma, issue #556): the parameters are in scope, and names of
-- the module and of modules nested in it are applied to them.
open import Agda.Builtin.Nat

module TopLevelParams (A : Set) (x : A) (n : Nat) where

y : A
y = x

m : Nat
m = suc n

module N (k : Nat) where
  f : Nat
  f = n + k

  g : A
  g = y

module O where
  h : A
  h = x

open N 3
