{-# OPTIONS --rewriting --local-confluence-check #-}
module AccPlusClauseConfluent where
-- `m + zero ↦ m` is joinable with both of `_+_`'s clauses.
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat
postulate +zero : ∀ m → m + zero ≡ m
{-# REWRITE +zero #-}
test : (λ m → suc m + zero) ≡ (λ m → suc m)
test = refl
