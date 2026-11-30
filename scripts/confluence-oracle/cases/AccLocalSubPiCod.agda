{-# OPTIONS --rewriting --local-confluence-check #-}
-- The hole K x of T ((x : A) → K x) is in a Pi codomain.
module AccLocalSubPiCod where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  A S : Set
  B C : Set
  T : Set → Set
  K : A → Set
  r1 : T ((x : A) → K x) ≡ B
  r2 : (x : A) → K x ≡ S
  r3 : T (A → S) ≡ B
{-# REWRITE r1 r2 r3 #-}
