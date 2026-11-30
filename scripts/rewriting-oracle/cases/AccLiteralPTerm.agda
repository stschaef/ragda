{-# OPTIONS --rewriting #-}
-- A literal on the left is a PTerm, matched by conversion: suc 2 is 3.
module AccLiteralPTerm where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat
postulate
  f : Nat → Nat
  r : f 3 ≡ 0
{-# REWRITE r #-}
t : f (suc 2) ≡ 0
t = refl
