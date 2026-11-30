{-# OPTIONS --rewriting --local-confluence-check #-}
-- g (A → A) in f X (g X) overlaps rewg only after forceEtaExpansion
-- turns it into λ x → g (A → A) x (Fail/Issue3810b, local check).
module RejLocalEtaFun where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  A : Set
  a b : A
  f : (X : Set) → X → A
  g : (X : Set) → X
  rewf₁ : f (A → A) (λ _ → a) ≡ a
  rewf₂ : (X : Set) → f X (g X) ≡ b
  rewg : (x : A) → g (A → A) x ≡ a
{-# REWRITE rewf₁ rewg rewf₂ #-}
