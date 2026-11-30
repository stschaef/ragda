-- A literal *before* the FROMNAT pragma is raw; one after it is overloaded.
-- `early` is fine; `late` has no IsNumber Nat instance.
module RejFromNatLaterBinding where
open import Agda.Builtin.Nat

record IsNumber (A : Set) : Set where
  field fromNat : Nat → A
open IsNumber {{...}} public

early : Nat
early = 3

{-# BUILTIN FROMNAT fromNat #-}

late : Nat
late = 3
