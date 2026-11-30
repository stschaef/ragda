{-# OPTIONS --rewriting #-}
-- The left-hand side reduces (LHSReduces): dropped.
module RejRuleLHSReduces where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data N : Set where
  z : N
  s : N → N
g : N → N
g n = n
postulate gz : g z ≡ s z
{-# REWRITE gz #-}
t : z ≡ s z
t = refl
