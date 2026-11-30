-- A record pattern at a data type (getRecordConstructor: ShouldBeRecordType).
module RejRecPatAtData where

open import Agda.Builtin.Nat

f : Nat → Nat
f record { } = zero
