{-# OPTIONS --rewriting #-}
module AccUsedArgBound where
-- A rule defined by a function whose argument is bound on the left.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate F : Nat → Nat
+0 : (n : Nat) → n + 0 ≡ n
+0 zero = refl
+0 (suc n) rewrite +0 n = refl
{-# REWRITE +0 #-}
test : (n : Nat) → F (n + 0) ≡ F n
test n = refl
