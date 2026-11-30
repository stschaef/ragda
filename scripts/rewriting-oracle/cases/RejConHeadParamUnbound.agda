{-# OPTIONS --rewriting #-}
-- At top level the constructor rule's parameter A is a pattern variable the
-- pattern never binds (a Con spine has no parameters), so makeSubstitution
-- fails and the rule never fires: c {Bool} and c' {Bool} stay distinct.
module RejConHeadParamUnbound where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data D (A : Set) : Set where
  c c' : D A
postulate rew : ∀ {A} → c {A} ≡ c' {A}
{-# REWRITE rew #-}
test : c {Bool} ≡ c' {Bool}
test = refl
