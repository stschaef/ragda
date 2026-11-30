-- The covering twin of RejRecPatMissingClause, with a value check.
module AccRecPatCover where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

record R : Set where
  constructor mk
  field
    b : Bool
    c : Bool

f : R → Bool
f record { b = true } = true
f record { b = false ; c = c } = c

t1 : f (mk false true) ≡ true
t1 = refl

t2 : f (mk false false) ≡ false
t2 = refl
