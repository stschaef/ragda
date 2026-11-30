{-# OPTIONS --rewriting #-}
-- A function with a rewrite rule is no longer injective
-- (updateDefsForRewrites' setNotInjective, Monad/State.hs:298): h _ ≡ true
-- must not be solved by inverting h's clauses to _ := z, since the rule
-- makes h p true as well.  The meta stays unsolved.
module RejInjectivityWithRule where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Bool
data N : Set where
  z : N
  s : N → N
h : N → Bool
h z = true
h (s _) = false
postulate
  p : N
  r : h p ≡ true
{-# REWRITE r #-}
t : h _ ≡ true
t = refl
