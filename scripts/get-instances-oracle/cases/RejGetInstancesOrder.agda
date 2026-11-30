module RejGetInstancesOrder where

open import GetInstancesBase

-- AccGetInstancesOrder with the general candidate first.
_ : cands (List Nat) ≡ (def (quote cList) [] ∷ def (quote cListNat) [] ∷ [])
_ = refl
