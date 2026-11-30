module RejAmbConCandidateTwoData where

open import Agda.Builtin.Nat

-- The counterpart of AccAmbConCandidateNonData: two candidates at data
-- types that both have a constructor `mk`, so neither is discarded and the
-- instance stays unresolved.

data A : Set where
  mk : Nat → A

data B : Set where
  mk : Nat → B

record C (T : Set) : Set where
  field get : T → Nat
open C ⦃ ... ⦄

postulate
  P : Set
  f : P → Nat

instance
  CA : C A
  CA .get (mk n) = n

  CB : C B
  CB .get (mk n) = n

  CP : C P
  CP .get = f

module _ (Q : Set) ⦃ _ : C Q ⦄ where
  test : Nat
  test = get (mk 3)
