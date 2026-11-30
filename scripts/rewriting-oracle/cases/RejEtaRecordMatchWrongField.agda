{-# OPTIONS --rewriting -WnoRewriteVariablesBoundInSingleton #-}
-- F (λ z → z , b) ↦ U must not fire on F h when h z .fst is a, not the
-- bound z: the eta-expanded first field does not match PBoundVar z.
module RejEtaRecordMatchWrongField where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  N : Set
  a : N
  U : Set
record P : Set where
  constructor _,_
  field
    fst : N
    snd : N
open P
postulate
  F : (N → P) → Set
  r : (b : N) → F (λ z → z , b) ≡ U
{-# REWRITE r #-}
h : N → P
h z .fst = a
h z .snd = z
t : F h ≡ U
t = refl
