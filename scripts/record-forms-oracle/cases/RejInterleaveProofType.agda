-- proof's type is P x with x = witness inlined, so it is IsTwo 3 here.
module RejInterleaveProofType where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record Exist {A : Set} (P : A → Set) : Set where
  field witness : A
  x = witness
  field proof : P x

data IsTwo : Nat → Set where
  two : IsTwo 2

e : Exist IsTwo
e = record { witness = 3 ; proof = two }
