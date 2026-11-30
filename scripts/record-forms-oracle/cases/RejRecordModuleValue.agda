-- AccRecordModuleParams with a wrong value for a body definition.
module RejRecordModuleValue where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record Exist {A : Set} (P : A → Set) : Set where
  field witness : A
  x = witness
  field proof : P x
  get : A
  get = witness

data IsTwo : Nat → Set where
  two : IsTwo 2

e : Exist IsTwo
e = record { witness = 2 ; proof = two }

t1 : Exist.get e ≡ 3
t1 = refl
