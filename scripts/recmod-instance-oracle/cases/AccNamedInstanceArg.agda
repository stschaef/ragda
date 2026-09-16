module AccNamedInstanceArg where

open import Prelude

record C (b : Bool) (A : Set) : Set where
  field p : A → T b

open C {{...}}

data D : Set where
  mk : D

postulate
  CD : C true D

-- Issue #3463: `instFinal` also names the inserted binder `r`, so it can be
-- given by name.  `CD` is deliberately *not* an instance, so the only way this
-- row can check is by the name landing on the binder.  Dropping the rename is
-- an over-rejection rather than a wrong accept, but it is a dropped directive
-- all the same.
ok : Yes
ok = p {{r = CD}} mk
