{-# OPTIONS --rewriting #-}
-- The twin of AccRuleInWhereLaterClause: the same where-block rule in r's
-- *only* clause.  No clause of r has been checked yet, so r is
-- isEmptyFunction and the rule is dropped with the warning
-- RewriteBeforeMutualFunctionDefinition (Rewriting.hs:243, #6643); `refl`
-- then needs f n = g n with no rule and agda rejects [UnequalTerms].
module RejRuleInWhereFirstClause where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

postulate
  f g    : Nat → Nat
  f-suc  : ∀ n → f n ≡ g n → f (suc n) ≡ g (suc n)
  rn0    : ∀ n → f n ≡ g n

r : (n : Nat) → f (suc n) ≡ g (suc n)
r n = f-suc n refl
  where
    rn : f n ≡ g n
    rn = rn0 n
    {-# REWRITE rn #-}
