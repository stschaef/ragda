-- An absurd pattern whose emptiness the unifier cannot decide: splitting
-- `x ≡ y` on postulates is stuck (no rule for `x =?= y`), so `splitLast` is
-- UnificationStuck and `checkEmptyType` answers DontKnow on no meta at all
-- (Empty.hs:94-96).  The IsEmpty constraint can never be discharged, and the
-- module is rejected with [UnsolvedConstraints] (upstream's Fail/Issue835).
-- Taking the absurd pattern on trust would prove ⊥ from any x ≡ y.
module RejIsEmptyStuckForever where

data ⊥ : Set where

data _≡_ {A : Set} (x : A) : A -> Set where
  refl : x ≡ x

postulate
  A : Set
  x y : A

f : x ≡ y -> ⊥
f ()
