{-# OPTIONS --rewriting #-}
module RewLibRule where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data N : Set where
  z : N
  s : N → N
postulate
  f : N → N
  fz : f z ≡ s z
{-# REWRITE fz #-}
