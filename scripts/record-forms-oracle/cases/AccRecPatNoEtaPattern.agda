-- A no-eta record declared `pattern` may be matched with a record pattern,
-- and the match is a real split: the value must be a constructor.
module AccRecPatNoEtaPattern where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

record R : Set where
  no-eta-equality
  pattern
  constructor mk
  field
    x : Nat
    b : Bool

get : R → Nat
get record { x = n } = n

isT : R → Bool
isT record { b = true } = true
isT record { b = false } = false

t1 : get (mk 5 true) ≡ 5
t1 = refl

t2 : isT (mk 0 false) ≡ false
t2 = refl
