{-# OPTIONS --rewriting --local-confluence-check #-}
-- RejGlobalAmbiguous under the local check: the critical pair at
-- suc m + suc n joins, so the module is accepted.
module AccLocalPlusOverlap where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

postulate
  _+_ : Nat → Nat → Nat
  plus-sl : (m n : Nat) → suc m + n ≡ suc (m + n)
  plus-sr : (m n : Nat) → m + suc n ≡ suc (m + n)

{-# REWRITE plus-sl plus-sr #-}

test : (m n : Nat) → suc m + suc n ≡ suc (suc (m + n))
test m n = refl
