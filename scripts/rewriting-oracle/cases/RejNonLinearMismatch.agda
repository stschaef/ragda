{-# OPTIONS --rewriting #-}
-- f x x ↦ z must not fire on f z (s z): the second occurrence of x is
-- checked by conversion (tellSub).
module RejNonLinearMismatch where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data N : Set where
  z : N
  s : N → N
postulate
  f : N → N → N
  r : ∀ x → f x x ≡ z
{-# REWRITE r #-}
t : f z (s z) ≡ z
t = refl
