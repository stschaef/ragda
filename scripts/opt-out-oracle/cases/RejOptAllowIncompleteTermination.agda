{-# OPTIONS --allow-incomplete-matches #-}
module RejOptAllowIncompleteTermination where
open import Agda.Builtin.Nat
-- Nothing else is switched off.
f : Nat → Nat
f zero = f zero
