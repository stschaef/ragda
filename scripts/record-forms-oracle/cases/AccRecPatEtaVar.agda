-- The eta twin of RejRecPatNoEtaStuck: with eta, a record-pattern match on
-- a variable computes (the split is translated to projections).
module AccRecPatEtaVar where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record R : Set where
  constructor mk
  field
    x : Nat

get : R → Nat
get record { x = n } = n

t : (r : R) → get r ≡ R.x r
t r = refl
