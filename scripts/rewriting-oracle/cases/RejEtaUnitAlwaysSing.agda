{-# OPTIONS --rewriting -WnoRewriteVariablesBoundInSingleton #-}
-- isDefSing's eta-record arm: the unit record One has no fields, so it is
-- AlwaysSing (foldr minDefSing AlwaysSing []).  Under the lambda, c : One is
-- then a PVar only if applied to every bound variable; it is not, so it
-- becomes a PTerm, c is not bound by the left-hand side, and the rule is
-- illegal and never fires.
module RejEtaUnitAlwaysSing where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  N : Set
  U : Set
record One : Set where
  constructor tt
postulate
  G : (N → One) → Set
  r : (c : One) → G (λ _ → c) ≡ U
{-# REWRITE r #-}
t : G (λ _ → tt) ≡ U
t = refl
