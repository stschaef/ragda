-- `X x = P y` has no solution: y is not among X's arguments, and no prune or
-- instantiation can make it one.  The `fvs ⊆ boundVars` test in `assign`
-- (MetaVars.hs:1088) must keep refusing after the solution is instantiated.
module RejOutOfScope where

data _≡_ {A : Set₁} (x : A) : A → Set where
  refl : x ≡ x

postulate
  A : Set
  P : A → Set

mutual
  X : A → Set
  X = _

  test : (x y : A) → X x ≡ P y
  test x y = refl
