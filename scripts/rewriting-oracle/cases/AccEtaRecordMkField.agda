{-# OPTIONS --rewriting #-}
-- NonLinMatch.hs PDef at a type that is an eta record only at match time
-- (A := P) against a constructor: g A x is split into its mkField
-- patterns g A x .fst and g A x .snd.
module AccEtaRecordMkField where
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
t : foo P (pair (fst (g P z)) (snd (g P z))) ≡ true
t = refl
