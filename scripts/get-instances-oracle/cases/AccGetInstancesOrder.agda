module AccGetInstancesOrder where

open import GetInstancesBase

-- Both list candidates fit `C (List Nat)`; insertCandidate puts the one that
-- specialises the other (cListNat) first.
_ : cands (List Nat) ≡ (def (quote cListNat) [] ∷ def (quote cList) [] ∷ [])
_ = refl
