{-# OPTIONS --rewriting #-}
-- The matcher's eta arm (NonLinMatch.hs, PDef at a type that is a Pi only at
-- match time): g A x against λ y → g (N → N) z y.  agda 2.9.0 does not
-- accept this: reallyFree blocks on an already-solved meta and addConstraint
-- hits __IMPOSSIBLE__ (Constraints.hs:83, exit 120).  ragda must not exit 0;
-- it refuses where a bound variable occurs next to a metavariable.
module RejEtaArmAgdaCrashes where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Bool
data N : Set where
  z : N
  s : N → N
postulate
  foo : (A : Set) → A → Bool
  g : (A : Set) → N → A
  r : (x : N) (A : Set) → foo A (g A x) ≡ true
{-# REWRITE r #-}
t : foo (N → N) (λ (y : N) → g (N → N) z y) ≡ true
t = refl
