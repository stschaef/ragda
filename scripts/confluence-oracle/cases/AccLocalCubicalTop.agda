{-# OPTIONS --cubical --rewriting --local-confluence-check #-}
-- Under --cubical: two rules for f that overlap at the top, f zero, and agree.
module AccLocalCubicalTop where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

postulate
  f : Nat → Nat
  f-any  : (n : Nat) → f n ≡ zero
  f-zero : f zero ≡ zero

{-# REWRITE f-any #-}
{-# REWRITE f-zero #-}

test : (n : Nat) → f n ≡ zero
test n = refl
