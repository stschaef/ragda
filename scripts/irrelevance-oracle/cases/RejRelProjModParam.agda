-- Twin of AccIrrProjModParam with a relevant field.  No modal declaration
-- anywhere, so a wrong accept is exit 0 rather than the field audit's 86.
module RejRelProjModParam where
record Sigma (A : Set) (P : A → Set) : Set where
  field
    fst : A
    snd : P fst
open Sigma
postulate
  A : Set
  P : A → Set
  x : A
module _ .(q : P x) where
  ex : Sigma A P
  fst ex = x
  snd ex = q
