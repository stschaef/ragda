-- Twin of AccRecBodyDef: `pick = true` selects `yes = false`.  A body
-- definition that read the wrong field, or the wrong record value, is
-- accepted here.
module RejRecBodyDef where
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
r = record { pick = true ; yes = false ; no = true }

w : T (R.choose r)
w = unit
