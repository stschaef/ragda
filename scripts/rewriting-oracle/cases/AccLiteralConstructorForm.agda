{-# OPTIONS --rewriting #-}
-- A constructor pattern matches a literal (constructorForm).
module AccLiteralConstructorForm where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat
postulate
  g : Nat → Nat
  r : ∀ n → g (suc n) ≡ n
{-# REWRITE r #-}
t : g 3 ≡ 2
t = refl
