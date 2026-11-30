{-# OPTIONS --rewriting -WnoRewriteVariablesBoundInSingleton #-}
-- F (λ z → z , b) ↦ U: the body z , b sits at the eta record type P, so
-- patternFrom takes its eta-record arm (NonLinPattern.hs:179) and builds
-- PDef _,_ [PBoundVar z, PVar b].
module AccEtaRecordConPattern where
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
t : F (λ z → z , a) ≡ U
t = refl
t' : (y : N) → F (λ z → z , y) ≡ U
t' y = refl
