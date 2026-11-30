module AccRecordModuleValue where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record Box (A : Set) : Set where
  field unbox : A

module B = Box (record { unbox = 3 })

test : B.unbox ≡ 3
test = refl

open Box (record { unbox = 5 }) renaming (unbox to five)

test2 : five ≡ 5
test2 = refl
