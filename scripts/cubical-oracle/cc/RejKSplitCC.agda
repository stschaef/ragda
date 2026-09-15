-- A coverage case the flag forbids: the K rule, reached through `--without-K`.
--
-- `--cubical-compatible` implies `--without-K`, and `Rules/LHS/Unify.hs:536`'s
-- `Deletion` step is the one that solves `x ≟ x`.  With it forbidden, splitting
-- on `refl` at `x ≡ x` is a `SplitError`:
--
--   I'm not sure if there should be a case for the constructor refl, because I
--   get stuck when trying to solve the following unification problems
--   (inferred index ≟ expected index):  x ≟ x
--   Possible reason why unification failed:
--     Cannot eliminate reflexive equation x = x of type A because K has been
--     disabled.
--
-- Its twin is `AccKSplitWithK.agda`, which `agda` 2.9.0 accepts.  **This port
-- refuses both** -- `KRule::Unimplemented`, because `Deletion` is not ported at
-- all -- so the `Acc` twin is reported OVER-REJECT and this `Rej` row is, for
-- now, passing for a reason weaker than the restriction.  The pair is written
-- so that that is visible rather than assumed.
{-# OPTIONS --cubical-compatible #-}
module RejKSplitCC where

data Unit : Set where
  unit : Unit

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

k : {A : Set} {x : A} → x ≡ x → Unit
k refl = unit
