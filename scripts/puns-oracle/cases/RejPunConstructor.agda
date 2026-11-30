{-# OPTIONS --hidden-argument-puns #-}
module RejPunConstructor where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- InvalidPun.Constructor: a pun may not name a constructor.
f : {zero : Nat} → Nat
f {zero} = zero
