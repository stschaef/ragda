{-# OPTIONS --rewriting --local-confluence-check #-}
-- The hole K a of T (K a → A) is in a Pi domain.
module RejLocalSubPiDom where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  A S : Set
  a : A
  B C : Set
  T : Set → Set
  K : A → Set
  r1 : T (K a → A) ≡ B
  r2 : (x : A) → K x ≡ S
  r3 : T (S → A) ≡ C
{-# REWRITE r1 r2 r3 #-}
