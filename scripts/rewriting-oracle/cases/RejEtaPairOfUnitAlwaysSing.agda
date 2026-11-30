{-# OPTIONS --rewriting -WnoRewriteVariablesBoundInSingleton #-}
-- isDefSing's eta-record arm takes the minimum over the fields: Two's
-- fields are both the unit One (AlwaysSing), so Two is AlwaysSing too, and
-- c : Two under the lambda is not a pattern variable: the rule is illegal.
module RejEtaPairOfUnitAlwaysSing where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  N : Set
  U : Set
record One : Set where
  constructor tt
record Two : Set where
  constructor _,_
  field
    p q : One
postulate
  G : (N → Two) → Set
  r : (c : Two) → G (λ _ → c) ≡ U
{-# REWRITE r #-}
t : G (λ _ → (tt , tt)) ≡ U
t = refl
