module AccGenModuleApp where

open import Agda.Primitive
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

private
  variable
    a : Level
    B : Set

record Box (A : Set a) : Set a where
  field unbox : A

-- `get`'s signature generalises over B, so the generaliser's own record
-- (Generalize.hs createGenRecordType) is added to the current module `Use`,
-- which is no record module; applying `Use` is an ordinary section
-- application.
module Use {A : Set a} (b : Box A) where
  open Box b
  get : (A → B) → B
  get k = k unbox

module U = Use (record { unbox = 3 })

test : U.get suc ≡ 4
test = refl
