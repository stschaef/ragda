-- An irrelevant module parameter is usable in an irrelevant copattern's
-- right-hand side: applyModalityToContext divides the ambient context too.
module AccIrrProjModParam where
record Sigma (A : Set) (P : A → Set) : Set where
  field
    fst : A
    .snd : P fst
open Sigma
postulate
  A : Set
  P : A → Set
  x : A
module _ .(q : P x) where
  ex : Sigma A P
  fst ex = x
  snd ex = q
