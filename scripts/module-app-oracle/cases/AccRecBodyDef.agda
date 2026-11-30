-- A definition after the last field is checked in the record module's
-- context ({A} (r : R A)), and a field named there is `r .field`
-- (projDropParsApply with the record value among the free variables).
module AccRecBodyDef where
open import Prelude0

record R (A : Set) : Set where
  field
    pick : Bool
    yes no : A
  choose : A
  choose = sel pick
    where
      sel : Bool → A
      sel true  = yes
      sel false = no

r : R Bool
r = record { pick = false ; yes = false ; no = true }

w : T (R.choose r)
w = unit
