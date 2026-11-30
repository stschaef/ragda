{-# OPTIONS --rewriting -WnoRewriteVariablesBoundInSingleton #-}
-- F (λ z → z , b) ↦ U fires on F h, where h z is stuck (a copattern
-- definition) but h z .fst = z: the matcher eta-expands h z at the eta
-- record P into h z .fst , h z .snd (NonLinMatch.hs:339, #3335 keeps the
-- constructor pattern's own arguments).
module AccEtaRecordMatchExpands where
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
h z .fst = z
h z .snd = a
t : F h ≡ U
t = refl
