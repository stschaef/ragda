-- A literal at a type with no IsNumber instance: instance search fails.
-- A port that kept the literal raw would report Nat ≠ Bool (also a
-- rejection), so the twin row AccNoNumberInstanceButNat checks the other
-- direction: a literal at Nat with FROMNAT bound and no Nat instance.
module RejNoNumberInstance where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

record IsNumber (A : Set) : Set where
  field fromNat : Nat → A
open IsNumber {{...}} public
{-# BUILTIN FROMNAT fromNat #-}

b : Bool
b = 1
