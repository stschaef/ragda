-- Twin of AccIrrProjDef: the field is relevant, so `p` is not usable.
module RejRelProjDef where
record Sigma (A : Set) (P : A → Set) : Set where
  field
    fst : A
    snd : P fst
open Sigma
postulate
  A : Set
  P : A → Set
  x : A
  .p : P x
ex : Sigma A P
fst ex = x
snd ex = p
