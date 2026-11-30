{-# OPTIONS --prop #-}
-- An irrelevant variable stays unusable in a term whose type is not a Prop.
module RejIrrVarInSet where

open import Agda.Builtin.Nat

g : .(n : Nat) → Nat
g n = n
