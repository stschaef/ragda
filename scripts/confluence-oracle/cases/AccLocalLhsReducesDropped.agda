{-# OPTIONS --rewriting --local-confluence-check #-}
-- f zero reduces by f-any when f-zero is checked, so f-zero is dropped
-- (LHSReduces, a non-error warning) and nothing is left to overlap.
module AccLocalLhsReducesDropped where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

postulate
  f : Nat → Nat
  f-any  : (n : Nat) → f n ≡ zero
  f-zero : f zero ≡ suc zero

{-# REWRITE f-any #-}
{-# REWRITE f-zero #-}
