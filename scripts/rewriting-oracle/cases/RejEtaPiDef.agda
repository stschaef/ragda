{-# OPTIONS --rewriting #-}
-- AccEtaPiDef against λ y → g NN z (s z): the eta-expanded pattern's
-- PTerm (var 0) does not equal s z, so the rule does not fire.
module RejEtaPiDef where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Bool
data N : Set where
  z : N
  s : N → N
NN : Set
NN = N → N
postulate
  foo : (A : Set) → A → Bool
  g : (A : Set) → N → A
  r : (x : N) (A : Set) → foo A (g A x) ≡ true
{-# REWRITE r #-}
t : foo NN (λ y → g NN z (s z)) ≡ true
t = refl
