{-# OPTIONS --rewriting #-}
-- A constructor parameter (A) also bound by the pattern (box A) makes the
-- rule illegal, VariablesBoundMoreThanOnce (#4755, Fail/Issue4755b): it is
-- dropped, and c (box Bool) stays distinct from one.
module RejConHeadParBoundTwice where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data Box : Set → Set₁ where
  box : (A : Set) → Box A
data D (A : Set) : Set₁ where
  c : Box A → D A
postulate
  one : {A : Set} → D A
  rew : ∀ A → c (box A) ≡ one
{-# REWRITE rew #-}
test : c (box Bool) ≡ one
test = refl
