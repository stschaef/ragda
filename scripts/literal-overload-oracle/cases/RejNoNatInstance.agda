-- FROMNAT bound and fromNat in scope, but no IsNumber Nat instance: even
-- `3 : Nat` is `fromNat 3` and has no instance.  A port that kept the
-- literal raw accepts.
module RejNoNatInstance where
open import Agda.Builtin.Nat

record IsNumber (A : Set) : Set where
  field fromNat : Nat → A
open IsNumber {{...}} public
{-# BUILTIN FROMNAT fromNat #-}

n : Nat
n = 3
