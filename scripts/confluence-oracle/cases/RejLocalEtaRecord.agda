{-# OPTIONS --rewriting --local-confluence-check #-}
-- g (Box A) in f X (g X) overlaps rewg only after forceEtaExpansion
-- turns it into box (g (Box A) .unbox) (Fail/Issue3810c, local check).
module RejLocalEtaRecord where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
record Box (A : Set) : Set where
  constructor box
  field
    unbox : A
open Box
postulate
  A : Set
  a b : A
  f : (X : Set) → X → A
  g : (X : Set) → X
  rewf₁ : f (Box A) (box a) ≡ a
  rewf₂ : (X : Set) → f X (g X) ≡ b
  rewg : g (Box A) .unbox ≡ a
{-# REWRITE rewf₁ rewg rewf₂ #-}
