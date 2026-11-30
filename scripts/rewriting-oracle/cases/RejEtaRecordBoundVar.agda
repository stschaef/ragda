{-# OPTIONS --rewriting #-}
-- AccEtaRecordBoundVar with fst for snd: p .snd does not match p .fst.
module RejEtaRecordBoundVar where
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
  K : (A : Set) → A → N
  H : (A : Set) → (A → N) → Bool
  r : (A : Set) → H A (λ p → K A p) ≡ true
{-# REWRITE r #-}
t : H P (λ p → K P (pair (fst p) (fst p))) ≡ true
t = refl
