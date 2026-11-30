{-# OPTIONS --rewriting #-}
-- NonLinMatch.hs PBoundVar at a type that is an eta record only at match
-- time (A := P): the bound p against pair (fst p) (snd p), through its
-- projections (PBoundVar i (ps ++ [Proj fld])).
module AccEtaRecordBoundVar where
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
t : H P (λ p → K P (pair (fst p) (snd p))) ≡ true
t = refl
