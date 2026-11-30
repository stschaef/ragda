-- The clause's variable shadows the postulate: the error is printed in the
-- scope of the right-hand side (`A` and `RejShadowedPostulate.A`), the
-- frame in the scope the clause was entered in.  (test/Fail/Issue998b.)
module RejShadowedPostulate where

postulate
  A : Set

data D : Set → Set₁ where
  d : (A : Set) → D A

f : Set → D A
f A = d A
