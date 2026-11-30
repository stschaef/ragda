-- A match on a no-eta record is a real split: get r does not reduce for a
-- variable r, so it is not definitionally R.x r.  (With eta it would be.)
module RejRecPatNoEtaStuck where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record R : Set where
  no-eta-equality
  pattern
  constructor mk
  field
    x : Nat

get : R → Nat
get record { x = n } = n

t : (r : R) → get r ≡ R.x r
t r = refl
