{-# OPTIONS --rewriting --confluence-check #-}
module AccGlobalConfluenceUnderLambda where
-- RejGlobalConfluenceUnderLambda with the missing rule added.
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  A : Set
  a : A
  F : (A → A) → A
  h k : A → A
  r1 : F (λ x → h x) ≡ a
  r2 : (x : A) → h x ≡ k x
  r3 : F (λ x → k x) ≡ a
{-# REWRITE r1 r2 r3 #-}
test : F (λ x → h x) ≡ a
test = refl
