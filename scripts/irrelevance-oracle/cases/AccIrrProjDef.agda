-- Succeed/Issue939: the right-hand side of an irrelevant copattern is
-- checked in an irrelevant context (checkLHS's updateModality), so an
-- irrelevant definition may be used there.
module AccIrrProjDef where
record Sigma (A : Set) (P : A → Set) : Set where
  field
    fst : A
    .snd : P fst
open Sigma
postulate
  A : Set
  P : A → Set
  x : A
  .p : P x
ex : Sigma A P
fst ex = x
snd ex = p
