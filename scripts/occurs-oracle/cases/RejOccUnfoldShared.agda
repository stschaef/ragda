-- AccOccUnfoldShared's twin: `f a x` reduces to `a`, but `f x a` (same head,
-- under `λ z`) reduces to `x`, which `_F` cannot depend on.  A reduct
-- cached under the wrong key (the head alone, say) or reused for another
-- handle would erase `x` here too: a wrong accept.
module RejOccUnfoldShared where

postulate
  A B : Set
  a : A
  p : A → (A → A) → B

f : A → A → A
f u v = u


data _≡_ {X : Set} (u : X) : X → Set where
  refl : u ≡ u

use : {F : B} → ((x : A) → F ≡ p (f a x) (λ z → f x a)) → Set
use _ = A

t : Set
t = use (λ x → refl)
