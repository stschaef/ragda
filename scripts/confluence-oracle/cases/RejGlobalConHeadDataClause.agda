{-# OPTIONS --rewriting --confluence-check #-}
-- Fail/Issue3538-2: a rule on the constructor c against the clause
-- unD (c X) = X of a function matching on it: RewriteAmbiguousRules.
module RejGlobalConHeadDataClause where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
{-# BUILTIN REWRITE _≡_ #-}
data D : Set₁ where
  c : Set → D
unD : D → Set
unD (c X) = X
postulate rew : c (Nat → Nat) ≡ c (Nat → Bool)
{-# REWRITE rew #-}
