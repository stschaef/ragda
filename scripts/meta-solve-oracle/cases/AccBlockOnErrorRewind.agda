-- The twin of RejBlockOnErrorLeak, in the over-reject direction.
--
-- The failed comparison `h _n false = h zero true` (at a blocked type) would
-- assign `_n := zero`; `blockOnError`'s `catchError` rewinds that.  `refl`
-- then solves `_n := suc zero`, `F (suc zero) = Top` holds, and the
-- postponed comparison succeeds at `Top` by eta.  Without the rewind `_n`
-- was already `zero`, and `refl : Eq zero (suc zero)` was an UnequalTerms.
module AccBlockOnErrorRewind where

data N : Set where
  zero : N
  suc  : N -> N

data Bool : Set where
  true  : Bool
  false : Bool

record Top : Set where
  constructor tt

data Eq {A : Set} (x : A) : A -> Set where
  refl : Eq x x

F : N -> Set
F zero    = Top
F (suc n) = Top

postulate
  h     : (n : N) -> Bool -> F n
  lemma : {n : N} -> Eq n (suc zero) -> Eq {F n} (h n false) (h n false)

test : Eq {F zero} (h zero true) (h zero true)
test = lemma refl
