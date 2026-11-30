-- Two clauses of `f` have the head `suc`, so `f X = suc _` has two
-- candidates and `invertFunction` must fall back (postpone), leaving X
-- unsolved: agda rejects.  Picking either clause would solve X and accept.
module RejInvertAmbiguous where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

f : Bool → Nat
f true  = suc zero
f false = suc (suc zero)

mutual
  X : Bool
  X = _

  test : f X ≡ suc zero
  test = refl
