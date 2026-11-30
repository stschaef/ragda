-- The body of an irrelevant lambda is a relevant position: the occurs
-- check's YesUnfold pass reduces `k x` to `a` there, so `_F` is solved by
-- `h (λ .y → g a)` although `x` is out of its scope (Occurs.hs underBinder).
module AccOccIrrLamReduce where

postulate
  A B : Set
  a : A
  g : A → B
  h : (.A → B) → B

k : A → A
k _ = a

data _≡_ {X : Set} (u : X) : X → Set where
  refl : u ≡ u

use : {F : B} → ((x : A) → F ≡ h (λ .y → g (k x))) → Set
use _ = A

t : Set
t = use (λ x → refl)
