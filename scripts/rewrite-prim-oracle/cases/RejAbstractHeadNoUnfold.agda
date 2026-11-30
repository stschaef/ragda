{-# OPTIONS --rewriting #-}
module RejAbstractHeadNoUnfold where
-- The rule fires on the abstract head, but the head's clauses still do
-- not: plus 1 1 is stuck, not 2.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
abstract
  plus : Nat → Nat → Nat
  plus x y = x + y
postulate x+0 : ∀ x → plus x 0 ≡ x
{-# REWRITE x+0 #-}
t : plus 1 1 ≡ 2
t = refl
