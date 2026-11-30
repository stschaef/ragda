-- The record's parameters are hidden on a body definition
-- (modifyContextInfo hideOrKeepInstance), so P cannot be given visibly.
module RejRecordModuleVisibleParam where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record Exist {A : Set} (P : A → Set) : Set where
  field witness : A
  get : A
  get = witness

data IsTwo : Nat → Set where
  two : IsTwo 2

e : Exist IsTwo
e = record { witness = 2 }

t4 : Exist.get IsTwo e ≡ 2
t4 = refl
