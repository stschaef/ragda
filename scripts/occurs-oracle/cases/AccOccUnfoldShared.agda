-- The YesUnfold pass reduces one shared subterm, `f a x`, met under two
-- contexts (at the top and under `λ z`): both reduce to `a`, so
-- `_F` is solved although `x` is out of its scope.  The walk keeps each
-- unblocked reduct by handle for the rest of the check, and the solution's
-- normal form starts from those reducts and remembers its own.
module AccOccUnfoldShared where

postulate
  A B : Set
  a : A
  p : A → (A → A) → B

f : A → A → A
f u v = u


data _≡_ {X : Set} (u : X) : X → Set where
  refl : u ≡ u

use : {F : B} → ((x : A) → F ≡ p (f a x) (λ z → f a x)) → Set
use _ = A

t : Set
t = use (λ x → refl)
