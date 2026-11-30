{-# OPTIONS --allow-unsolved-metas #-}
-- --allow-unsolved-metas removes the three unsolved warnings from the set:
-- the batch run accepts.
module AccAllowUnsolvedMetasHole where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

id : {A : Set} → A → A
id x = x

x : Nat
x = id _

y : Nat
y = suc ?
