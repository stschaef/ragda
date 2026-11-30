{-# OPTIONS --rewriting #-}
module RejProjLHSOtherField where
-- AccProjLHS's rule is about `fst`; `snd` does not rewrite.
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
test : P (s .snd) → P (r .snd)
test p = p
