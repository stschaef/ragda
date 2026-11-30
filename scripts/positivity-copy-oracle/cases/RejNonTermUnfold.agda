-- ragda-error: NotStrictlyPositive
-- Fail/Issue653's shape: A is not yet termination-checked when the
-- positivity checker normalises B's constructor telescope, so it must not
-- be unfolded (Rules/Decl.hs mutualChecks drops UnconfirmedReductions).
module RejNonTermUnfold where

postulate
  P : {A : Set} → (A → Set) → Set

mutual
  {-# NON_TERMINATING #-}
  A : Set
  A = P B

  data B : A → Set where
    c : (a : A) → B a
