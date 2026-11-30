{-# OPTIONS --rewriting #-}
module RejPlusZeroWrongValue where
-- The rule fires, and gives m, not zero.
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat
postulate +zero : ∀ m → m + zero ≡ m
{-# REWRITE +zero #-}
test : (λ m → m + zero) ≡ (λ m → zero)
test = refl
