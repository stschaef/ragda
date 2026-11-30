{-# OPTIONS --rewriting #-}
module AccProjLHS where
-- A left-hand side ending in a projection (Succeed/RewritingEtaContract):
-- `r .fst` is `PDef r [Proj fst]` (NonLinPattern.hs:80, NonLinMatch.hs:186).
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
record Two (A : Set) : Set where
  field fst snd : A
open Two
postulate
  A : Set
  P : A → Set
  r s : Two A
  rew : r .fst ≡ s .fst
{-# REWRITE rew #-}
test : P (s .fst) → P (r .fst)
test p = p
