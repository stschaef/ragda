module AccUsingNoEtaPattern where

open import UsingBase

-- A `pattern` record without eta: agda 2.9.0 accepts the let-pattern and
-- only warns (ShouldBeEtaRecordPattern, RecordPatterns.hs:91).
get : NoEtaPat → Nat
get r using mkp n ← r = n
