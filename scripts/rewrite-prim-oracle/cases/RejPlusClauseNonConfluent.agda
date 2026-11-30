{-# OPTIONS --rewriting --local-confluence-check #-}
module RejPlusClauseNonConfluent where
-- `m + zero ↦ zero` against `_+_`'s own clause `suc m + n = suc (m + n)`:
-- suc m + zero is suc zero by the clause and zero by the rule.  The
-- critical pair is only found if a Primitive's clauses are rules too
-- (defClauses, Monad/Base.hs:3844).
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat
postulate bad : ∀ m → m + zero ≡ zero
{-# REWRITE bad #-}
