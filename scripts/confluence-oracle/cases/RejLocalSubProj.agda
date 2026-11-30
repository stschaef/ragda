{-# OPTIONS --rewriting --local-confluence-check #-}
-- The hole g (r .fst) sits after a projection in the spine of h.
module RejLocalSubProj where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Sigma
postulate
  A : Set
  a b : A
  g : A → A
  h : Σ A (λ _ → A) → A → A
  r1 : (p : Σ A (λ _ → A)) → h p (g (fst p)) ≡ a
  r2 : (x : A) → g x ≡ b
  r3 : (p : Σ A (λ _ → A)) → h p b ≡ b
{-# REWRITE r1 r2 r3 #-}
