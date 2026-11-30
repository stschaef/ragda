-- A constructor's domain sort `Set l` fits in `Set (lsuc l)`, also at an
-- instantiated level.
module AccDataSize where

open import Agda.Primitive

postulate X : Set

data E (l : Level) : Set (lsuc l) where
  c : (A : Set l) → A → E l

e : E (lsuc lzero)
e = c Set X
