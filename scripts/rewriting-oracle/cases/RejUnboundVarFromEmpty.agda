{-# OPTIONS --rewriting #-}
-- Fail/Issue5238: x : ⊥ is not bound by the left-hand side, so the rule
-- is illegal; kept, it would prove t0 ≡ t1 from nothing.
module RejUnboundVarFromEmpty where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data ⊥ : Set where
postulate
  T : Set
  t0 : T
  t1 : T
postulate
  foo : ⊥ → t0 ≡ t1
{-# REWRITE foo #-}
test : t0 ≡ t1
test = refl
