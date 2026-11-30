module RejGenModuleAppValue where

open import Agda.Primitive
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

private
  variable
    a : Level
    B : Set

record Box (A : Set a) : Set a where
  field unbox : A

module Use {A : Set a} (b : Box A) where
  open Box b
  get : (A → B) → B
  get k = k unbox

module U = Use (record { unbox = 3 })

-- The application really passes the record value.
test : U.get suc ≡ 3
test = refl
