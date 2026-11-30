{-# OPTIONS --rewriting --confluence-check #-}
-- The two plus rules overlap at suc m + suc n and no rule has that
-- left-hand side: RewriteAmbiguousRules (checkCriticalPair's global arm).
-- AccLocalPlusOverlap is the same file under the local check, where the
-- pair joins.
module RejGlobalAmbiguous where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

postulate
  _+_ : Nat → Nat → Nat
  plus-sl : (m n : Nat) → suc m + n ≡ suc (m + n)
  plus-sr : (m n : Nat) → m + suc n ≡ suc (m + n)

{-# REWRITE plus-sl plus-sr #-}
