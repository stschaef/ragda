-- Twin of AccIrrProjDef: the irrelevance of the `snd` clause does not leak
-- into the relevant `fst` clause.
module RejIrrProjOtherField where
record Sigma (A : Set) (P : A → Set) : Set where
  field
    fst : A
    .snd : P fst
open Sigma
postulate
  A : Set
  P : A → Set
  .x : A
  p : P x
ex : Sigma A P
fst ex = x
snd ex = p
