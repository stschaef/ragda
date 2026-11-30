{-# OPTIONS --rewriting --confluence-check #-}
-- AccLocalLhsReducesDropped under the global check: checkNoLhsReduction is
-- skipped (Rewriting.hs:417), so f zero ↦ suc zero is kept although f zero
-- already reduces, and the triangle property for it fails.
module RejGlobalLhsReducesKept where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

postulate
  f : Nat → Nat
  f-any  : (n : Nat) → f n ≡ zero
  f-zero : f zero ≡ suc zero

{-# REWRITE f-any #-}
{-# REWRITE f-zero #-}
