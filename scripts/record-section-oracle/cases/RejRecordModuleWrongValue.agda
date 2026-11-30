module RejRecordModuleWrongValue where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record Box (A : Set) : Set where
  field unbox : A

-- `module B = Box v`: the record module applied to a record value; the
-- copied projection is that value's field.
module B = Box (record { unbox = 3 })

test : B.unbox ≡ 4
test = refl
