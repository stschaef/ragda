{-# OPTIONS --rewriting --local-confluence-check #-}
-- plus m zero ↦ m and plus m (suc n) ↦ suc (plus m n) against plus's clauses:
-- every critical pair joins (test/Succeed/RewritingNat).
module AccLocalRuleVsClause where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

plus : Nat → Nat → Nat
plus zero    n = n
plus (suc m) n = suc (plus m n)

postulate
  plus-zero : (m : Nat) → plus m zero ≡ m
  plus-suc  : (m n : Nat) → plus m (suc n) ≡ suc (plus m n)

{-# REWRITE plus-zero #-}
{-# REWRITE plus-suc #-}

test : (m : Nat) → plus m (suc zero) ≡ suc m
test m = refl
