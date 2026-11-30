module RejUsingNoEtaPatternEta where

open import UsingBase

-- Binding by projections does not give the record eta: a neutral `r` is not
-- the constructor applied to its projections.
rebuild : NoEtaPat → NoEtaPat
rebuild r using mkp n ← r = mkp n

no-eta : (r : NoEtaPat) → rebuild r ≡ r
no-eta r = refl
