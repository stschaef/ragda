{-# OPTIONS --rewriting --local-confluence-check #-}
module AccPiPatternConfluent where
-- The overlap at F (A → A) is joinable: both sides are A.
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  A : Set
  F : Set → Set
  rew₁ : F (A → A) ≡ A
  rew₂ : (X : Set) → F (X → X) ≡ X
{-# REWRITE rew₁ rew₂ #-}
test : (X : Set) → F (X → X) ≡ X
test X = refl
