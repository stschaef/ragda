{-# OPTIONS --rewriting --local-confluence-check #-}
-- A rule for a function defined by clauses: plus zero zero is zero by the
-- clause and suc zero by the rule.  Step 1 against getClausesAsRewriteRules.
module RejLocalRuleVsClause where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

plus : Nat → Nat → Nat
plus zero    n = n
plus (suc m) n = suc (plus m n)

postulate
  plus-bad : (m : Nat) → plus m zero ≡ suc m

{-# REWRITE plus-bad #-}
