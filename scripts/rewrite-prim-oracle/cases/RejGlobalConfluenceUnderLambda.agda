{-# OPTIONS --rewriting --confluence-check #-}
module RejGlobalConfluenceUnderLambda where
-- `F (λ x → h x)` rewrites to `a`, and in parallel `h x ↦ k x` under the
-- binder gives `F (λ x → k x)`, which has no rule: the triangle property
-- fails.  Seen only if parReduce goes under the lambda (Confluence.hs:615).
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  A : Set
  a : A
  F : (A → A) → A
  h k : A → A
  r1 : F (λ x → h x) ≡ a
  r2 : (x : A) → h x ≡ k x
{-# REWRITE r1 r2 #-}
