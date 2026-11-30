{-# OPTIONS --rewriting --confluence-check #-}
-- sortRulesOfSymbol: f zero ↦ g zero is more specific than f n ↦ zero, so
-- it is tried first, ρ(f zero) = g zero, and the other reduct zero does not
-- step to g zero: RewriteMissingRule.  Left in the order they were added
-- (newest first), ρ(f zero) would be zero and the triangle would close.
module RejGlobalSortedRules where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

postulate
  f g : Nat → Nat
  g-zero : g zero ≡ zero
  f-zero : f zero ≡ g zero
  f-any  : (n : Nat) → f n ≡ zero

{-# REWRITE g-zero #-}
{-# REWRITE f-zero #-}
{-# REWRITE f-any #-}
