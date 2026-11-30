module AccOpenInstance where

open import Prelude

record C (b : Bool) (A : Set) : Set where
  field p : A → T b

open C {{...}}

data D : Set where
  mk : D

postulate
  instance CD : C true D

-- `open C {{...}}` must give `p : {b : Bool} {A : Set} {{r : C b A}} → A → T b`.
-- Without `instFinal` the record value stays a *visible* binder and `p mk`
-- reads `mk` as the record, so this row is the must-fail witness for the
-- rewrite.  The `T` in the result type is what makes the row see *which*
-- instance was picked: `CD` fixes `b := true`, so `p mk : Yes`.
ok : Yes
ok = p mk
