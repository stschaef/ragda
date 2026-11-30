{-# OPTIONS --rewriting #-}
-- A rule whose head is a constructor (Rewriting.hs:299, getFullyAppliedConType):
-- k b ↦ e0 is tried when k b is reduced (unfoldDefinitionStep's Constructor
-- arm), so k false and k true are both e0.
module AccConHeadFires where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data E : Set where
  k : Bool → E
  e0 : E
postulate
  rew : (b : Bool) → k b ≡ e0
{-# REWRITE rew #-}
t : k false ≡ k true
t = refl
