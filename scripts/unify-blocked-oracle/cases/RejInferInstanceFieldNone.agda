module RejInferInstanceFieldNone where

open import Agda.Builtin.Nat

record C : Set where
  field k : Nat

record P : Set where
  field
    v : Nat
    ⦃ i ⦄ : C

-- No instance of C: the inferred clause's instance search fails
-- (InstanceNoCandidate, test/Fail/Issue2288).
p : P
P.v p = 1
