-- The positive twin of RejProjVarNeg.  Accepted only if the projection's own
-- `defArgOccurrences = [StrictPos]` (Rules/Record.hs:625) is in place: with an
-- empty list the record value would count as `Mixed`.
module AccProjVarPos where

open import ProjCommon

data Good : Set
F : Wrap → Bool → Set

data Good where
  c : (b : Bool) → F (record { Ty = Good }) b → Good

F w true  = Ty w
F w false = ⊥
