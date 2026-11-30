{-# OPTIONS --rewriting #-}
-- AccEtaRecordMkField with fst for snd: the mkField pattern g A x .snd does
-- not match g P z .fst, so the rule does not fire.
module RejEtaRecordMkField where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Bool
data N : Set where
  z : N
  s : N → N
record P : Set where
  constructor pair
  field fst snd : N
open P
postulate
  foo : (A : Set) → A → Bool
  g : (A : Set) → N → A
  r : (x : N) (A : Set) → foo A (g A x) ≡ true
{-# REWRITE r #-}
t : foo P (pair (fst (g P z)) (fst (g P z))) ≡ true
t = refl
