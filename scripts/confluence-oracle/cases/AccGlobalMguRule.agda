{-# OPTIONS --rewriting --confluence-check #-}
-- RejGlobalAmbiguous plus the rule for the most general unifier
-- (Confluence.hs's own example): checkEqualLHS finds it, the triangle
-- property holds, the module is accepted.
module AccGlobalMguRule where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

postulate
  _+_ : Nat → Nat → Nat
  plus-sl : (m n : Nat) → suc m + n ≡ suc (m + n)
  plus-sr : (m n : Nat) → m + suc n ≡ suc (m + n)
  plus-ss : (m n : Nat) → suc m + suc n ≡ suc (suc (m + n))

{-# REWRITE plus-sl plus-sr plus-ss #-}

test : (m n : Nat) → suc m + suc n ≡ suc (suc (m + n))
test m n = refl
