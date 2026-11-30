{-# OPTIONS --rewriting #-}
-- updateDefsForRewrites: a function with a rule is NotInjective.  Inverting
-- g by its clauses would solve _ := s z (the only clause with head c), but
-- g (k x) ↦ c gives g another way to reach c, so agda leaves the meta
-- unsolved.
module RejRuleHeadNotInjective where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data N : Set where
  z : N
  s : N → N
postulate
  c d : N
  k : N → N
g : N → N
g z = d
g (s z) = c
g (s (s n)) = d
postulate r : ∀ x → g (k x) ≡ c
{-# REWRITE r #-}
t : g _ ≡ c
t = refl
