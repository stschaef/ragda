{-# OPTIONS --rewriting #-}
module RejProjLHSOtherFieldRhs where
-- The rule rewrites `r .fst` to `s .snd`; `r .snd` must not match it.  A
-- matcher that ignores the projection's name makes this typecheck.
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
record Two (A : Set) : Set where
  field fst snd : A
open Two
postulate
  A : Set
  P : A → Set
  r s : Two A
  rew : r .fst ≡ s .snd
{-# REWRITE rew #-}
test : P (s .snd) → P (r .snd)
test p = p
