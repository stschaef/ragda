module RejPartialCoveredCaseReduces where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
-- Only the coverage warning: the covered case reduces, so p checks and
-- nothing else is reported.
f : Bool → Bool
f true = false
p : f true ≡ false
p = refl
