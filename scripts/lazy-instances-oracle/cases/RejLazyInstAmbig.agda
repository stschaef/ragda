{-# OPTIONS --experimental-lazy-instances #-}
-- Two instances at the same type stay ambiguous whatever the timing.
module RejLazyInstAmbig where

open import Agda.Builtin.Nat

record Default (A : Set) : Set where
  field def : A
open Default ⦃ ... ⦄

instance
  d1 : Default Nat
  d1 = record { def = 3 }
  d2 : Default Nat
  d2 = record { def = 4 }

x : Nat
x = def
