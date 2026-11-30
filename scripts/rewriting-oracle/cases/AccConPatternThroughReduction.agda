{-# OPTIONS --rewriting #-}
-- The argument is reduced before it is matched: one = s z.
module AccConPatternThroughReduction where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data N : Set where
  z : N
  s : N → N
one : N
one = s z
postulate
  g : N → N
  r : ∀ x → g (s x) ≡ x
{-# REWRITE r #-}
t : g one ≡ z
t = refl
