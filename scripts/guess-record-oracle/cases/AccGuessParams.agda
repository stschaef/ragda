-- The unique candidate is parameterised: newArgsMeta invents the
-- parameter, which the field's value then solves.
module AccGuessParams where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

record Box (A : Set) : Set where
  field unbox : A

x = record { unbox = true }

chk : Box.unbox x ≡ true
chk = refl
