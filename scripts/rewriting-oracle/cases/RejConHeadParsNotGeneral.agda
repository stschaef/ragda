{-# OPTIONS --rewriting #-}
-- Constructor parameters that are not distinct variables make the rule
-- illegal (ConstructorParametersNotGeneral): it is dropped, so c {Bool}
-- {Bool} does not become c' (Succeed/RewriteConstructorParsNotGeneral, plus
-- a use).
module RejConHeadParsNotGeneral where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data D (A B : Set) : Set where
  c c' : D A B
postulate rew : c {Bool} {Bool} ≡ c' {Bool} {Bool}
{-# REWRITE rew #-}
test : c {Bool} {Bool} ≡ c' {Bool} {Bool}
test = refl
