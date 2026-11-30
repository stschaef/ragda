-- Twin of AccOpenVarRec: the copatterns swap the fields, so `q` of `M.h`
-- is the original's `p`, `false`.
module RejOpenVarRec where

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

w2 : T (R.q (M.h record { p = false ; q = true }))
w2 = unit
