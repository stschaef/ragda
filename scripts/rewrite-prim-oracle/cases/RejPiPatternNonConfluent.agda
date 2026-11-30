{-# OPTIONS --rewriting --local-confluence-check #-}
module RejPiPatternNonConfluent where
-- Two rules whose left-hand sides carry a PPi pattern overlap at
-- F (A → A): A by one, B by the other.  The critical pair is only found if
-- nlPatToTerm turns the PPi back into a Pi (NonLinPattern.hs:249).
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  A B : Set
  F : Set → Set
  rew₁ : F (A → A) ≡ A
  rew₂ : (X : Set) → F (X → X) ≡ B
{-# REWRITE rew₁ rew₂ #-}
