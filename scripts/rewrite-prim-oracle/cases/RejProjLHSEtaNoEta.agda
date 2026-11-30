{-# OPTIONS --rewriting #-}
module RejProjLHSEtaNoEta where
-- AccProjLHSEta at a record without eta: r and s stay distinct.
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
record Box (A : Set) : Set where
  no-eta-equality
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
