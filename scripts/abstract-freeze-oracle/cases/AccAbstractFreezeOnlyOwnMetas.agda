module AccAbstractFreezeOnlyOwnMetas where

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open _×_

All : {X : Set} → (X → Set) → Set
All {X} P = (x : X) → P x

postulate
  N : Set
  R : N → N → Set
  r : (a b : N) → R a b

g : All {N × N} (λ p → R (fst p) (snd p)) → Set
g _ = N

h : Set
h = g m
  where
  m : All (λ (a , b) → R a b)
  m (a , b) = r a b

  abstract
    k : N → N
    k x = x
