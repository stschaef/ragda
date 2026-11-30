-- `blockOnError` is `catchError` (Reduce.hs:162), so a TypeError under a
-- blocked type rewinds the state before the comparison is postponed.
--
-- `lemma {_n}`'s type is compared with `test`'s.  The implicit `F _n = Top`
-- cannot be solved (F is stuck on `_n` and not injective), so the explicit
-- arguments are compared at an anti-unified meta type.  There `h _n false =
-- h zero true` first assigns `_n := zero`, then fails on `false = true`.
-- Upstream rewinds `_n` and postpones: nothing else solves `_n`, so agda
-- reports UnsolvedConstraints.  Without the rewind `_n := zero` survived,
-- `F zero = Top` held, the type became `Top`, and eta made the postponed
-- comparison succeed: a WRONG-ACCEPT.
module RejBlockOnErrorLeak where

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
  lemma : {n : N} -> Eq {F n} (h n false) (h n false)

test : Eq {F zero} (h zero true) (h zero true)
test = lemma
