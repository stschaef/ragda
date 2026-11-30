{-# OPTIONS --rewriting #-}
module AccProjLHSEta where
-- Succeed/RewritingEtaContract: r ≡ s by eta, through the rule on
-- `r .unbox`.  `r` is not neutral to conversion once a rule with a
-- projection pattern is headed by it (`setCopatternLHS`, Monad/State.hs:301).
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
record Box (A : Set) : Set where
  constructor box
  field unbox : A
open Box
postulate
  A : Set
  r s : Box A
  rew : r .unbox ≡ s .unbox
{-# REWRITE rew #-}
ext : r ≡ s
ext = refl
