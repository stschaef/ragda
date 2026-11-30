{-# OPTIONS --rewriting #-}
module RejProjLHSNoRule where
-- AccProjLHS without the REWRITE pragma.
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
test : P (s .fst) → P (r .fst)
test p = p
