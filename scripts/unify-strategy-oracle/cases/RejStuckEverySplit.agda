-- AccStuckTryNextSplit's must-fail twin: the soft UnificationStuck is
-- reported once *every* split has failed.  Under --without-K the split of
-- `refl : x ≡ x` is stuck (Deletion is the K rule, Unify.hs:541); the other
-- split, on `true`, succeeds but does not help, so the clause is rejected
-- with [SplitError.UnificationStuck].  A checker that let the later split
-- stand in for the stuck one would prove K.
{-# OPTIONS --without-K #-}
module RejStuckEverySplit where

data Bool : Set where
  true false : Bool

data _≡_ {A : Set} (x : A) : A -> Set where
  refl : x ≡ x

k : {A : Set} {x : A} (p : x ≡ x) (b : Bool) -> p ≡ refl
k refl true  = refl
k refl false = refl
