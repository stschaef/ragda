-- The twin of RejShadowedPostulate: the result type names the variable.
module AccShadowedPostulate where

postulate
  A : Set

data D : Set → Set₁ where
  d : (A : Set) → D A

f : (A : Set) → D A
f A = d A
