module AccGetInstancesFilter where

open import GetInstancesBase

-- getInstanceCandidates (InstanceArguments.hs:415): only the candidates whose
-- type fits the goal survive checkCandidates.
_ : cands Nat ≡ (def (quote cNat) [] ∷ [])
_ = refl

_ : cands Bool ≡ (def (quote cBool) [] ∷ [])
_ = refl
