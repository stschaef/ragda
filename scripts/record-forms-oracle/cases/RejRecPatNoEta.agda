-- Matching on a no-eta record without the `pattern` directive is not
-- allowed (Rules/LHS.hs checkMatchingAllowed: SplitOnNonEtaRecord).
module RejRecPatNoEta where

open import Agda.Builtin.Nat

record R : Set where
  no-eta-equality
  constructor mk
  field
    x : Nat

get : R → Nat
get record { x = n } = n
