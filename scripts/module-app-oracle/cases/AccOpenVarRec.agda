-- `open R r` with `r` the module's own (innermost) parameter: copyDef's
-- isVar0 disjunct keeps p and q projections, so `p h = q` is a copattern
-- and `g = q` is `r .q` (projDropParsApply with the record value among the
-- free variables).
module AccOpenVarRec where

data Bool : Set where
  true false : Bool

record Unit : Set where
  constructor unit

data Empty : Set where

T : Bool → Set
T true  = Unit
T false = Empty

record R (A : Set) : Set where
  field
    p q : A

module M {A : Set} (r : R A) where
  open R r
  g : A
  g = q

  h : R A
  p h = q
  q h = p

w : T (M.g record { p = false ; q = true })
w = unit

w2 : T (R.p (M.h record { p = false ; q = true }))
w2 = unit
