-- A relevant copattern's right-hand side may not use an irrelevant pattern
-- variable.  No modal declaration anywhere, so a wrong accept is exit 0.
module RejRelProjVar where
record Sigma (A : Set) (P : A → Set) : Set where
  field
    fst : A
    snd : P fst
open Sigma
postulate
  A : Set
  P : A → Set
  x : A
f : .(P x) → Sigma A P
fst (f y) = x
snd (f y) = y
