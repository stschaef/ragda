{-# OPTIONS --rewriting #-}
-- With k b ↦ e0, both sides of k _ ≡ k true reduce to e0, so nothing
-- determines the meta and agda reports it unsolved.  Comparing k _ with
-- k true as constructor applications (which a missed rewrite would do)
-- solves _ := true and accepts.
module RejConHeadMetaNotSolved where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data E : Set where
  k : Bool → E
  e0 : E
postulate
  rew : (b : Bool) → k b ≡ e0
{-# REWRITE rew #-}
t : k _ ≡ k true
t = refl
