{-# OPTIONS --rewriting #-}
-- Succeed/RewritingRuleInWhereBlock without --confluence-check.  The REWRITE
-- sits in the `where` block of r's *second* clause.  Upstream adds every
-- clause to the signature as soon as it checks (Rules/Def.hs:292), so r is
-- not isEmptyFunction there and #6643's mutual check (Rewriting.hs:243)
-- lets the rule in: f n ↦ g n over the where module's parameter n.
module AccRuleInWhereLaterClause where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

postulate
  f g    : Nat → Nat
  f-zero : f zero ≡ g zero
  f-suc  : ∀ n → f n ≡ g n → f (suc n) ≡ g (suc n)

r : (n : Nat) → f n ≡ g n
r zero = f-zero
r (suc n) = f-suc n refl
  where
    rn : f n ≡ g n
    rn = r n
    {-# REWRITE rn #-}
