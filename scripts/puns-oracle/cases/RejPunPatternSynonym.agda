{-# OPTIONS --hidden-argument-puns #-}
module RejPunPatternSynonym where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

pattern one = suc zero

f : {one : Nat} → Nat
f {one} = 1
