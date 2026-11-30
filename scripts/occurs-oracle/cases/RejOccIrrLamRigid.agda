-- Twin of AccOccIrrLamReduce: the out-of-scope `x` sits strongly rigid
-- (under a constructor) in the relevant body of an irrelevant lambda.
-- agda raises MetaCannotDependOn; `_F := c (λ .y → x)` would be ill-scoped.
module RejOccIrrLamRigid where

postulate
  A : Set

data D : Set where
  c : (.A → A) → D

data _≡_ {X : Set} (u : X) : X → Set where
  refl : u ≡ u

use : {F : D} → ((x : A) → F ≡ c (λ .y → x)) → Set
use _ = A

t : Set
t = use (λ x → refl)
