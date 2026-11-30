{-# OPTIONS --rewriting --confluence-check #-}
module RejCopatternClauseNonConfluent where
-- The global check reads `c`'s copattern clauses as rules with a `Proj`
-- pattern (Clause.hs); `c .fst ↦ suc zero` overlaps `c .fst = zero`.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
record Two (A : Set) : Set where
  field fst snd : A
open Two
c : Two Nat
c .fst = zero
c .snd = zero
postulate bad : c .fst ≡ suc zero
{-# REWRITE bad #-}
t : zero ≡ suc zero
t = refl
