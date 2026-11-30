{-# OPTIONS --rewriting -WnoRewriteVariablesBoundInSingleton #-}
-- isDefSing's eta-record arm: a field of the postulated type N is
-- NeverSing, so the record Mix (one unit field, one N field) is NeverSing
-- and c : Mix under the lambda is a pattern variable; the rule fires.
module AccEtaPairMaybeSing where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  N : Set
  a : N
  U : Set
record One : Set where
  constructor tt
record Mix : Set where
  constructor _,_
  field
    p : One
    q : N
postulate
  G : (N → Mix) → Set
  r : (c : Mix) → G (λ _ → c) ≡ U
{-# REWRITE r #-}
t : G (λ _ → (tt , a)) ≡ U
t = refl
