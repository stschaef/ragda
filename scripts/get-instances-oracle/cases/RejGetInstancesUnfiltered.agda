module RejGetInstancesUnfiltered where

open import GetInstancesBase

-- A candidate whose type does not fit the goal is not returned.
_ : cands Nat ≡ (def (quote cNat) [] ∷ def (quote cBool) [] ∷ [])
_ = refl
