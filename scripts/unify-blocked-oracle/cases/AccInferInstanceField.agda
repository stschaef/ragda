module AccInferInstanceField where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record C : Set where
  field k : Nat

record P : Set where
  field
    v : Nat
    ⦃ i ⦄ : C

instance
  c5 : C
  c5 = record { k = 5 }

-- The instance field has no clause: coverage infers it by instance search
-- (inferMissingClause, Coverage.hs:692) and adds the clause at the end.
p : P
P.v p = 1

test : C.k (P.i p) ≡ 5
test = refl
