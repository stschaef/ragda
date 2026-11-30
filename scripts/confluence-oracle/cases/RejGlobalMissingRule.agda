{-# OPTIONS --rewriting --confluence-check #-}
-- Fail/Issue3810a over Nat: f zero ↦ suc zero, and f ↦ λ _ → zero, so
-- f zero also steps to zero, which does not step to suc zero: the triangle
-- property fails for the first rule, RewriteMissingRule.
module RejGlobalMissingRule where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

postulate
  f : Nat → Nat
  f-zero : f zero ≡ suc zero
  f-eta  : f ≡ λ _ → zero

{-# REWRITE f-zero #-}
{-# REWRITE f-eta #-}
