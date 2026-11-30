{-# OPTIONS --rewriting #-}
-- A constructor rule's parameters must be distinct variables
-- (checkParametersAreGeneral) and count as bound.  In module M (A) the rule
-- is instantiated to M's A, which a Con spine never mentions, so it fires
-- on c {B} for any B (Succeed/RewriteConstructorParsAreGeneral).
module AccConHeadParams where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data D (A : Set) : Set where
  c c' : D A
module M (A : Set) where
  postulate rew : c {A} ≡ c' {A}
  {-# REWRITE rew #-}
  test : ∀ {B} → c {B} ≡ c' {B}
  test = refl
