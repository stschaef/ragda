module AccTermNeedsUnfold where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

record R : Set where
  field
    a : Bool
    b : a ≡ true
open R

-- RejNonTermNeedsUnfold without the pragma: the published first clause
-- fires while the second is checked (Succeed/Issue907).
bla : R
a bla = true
b bla = refl
