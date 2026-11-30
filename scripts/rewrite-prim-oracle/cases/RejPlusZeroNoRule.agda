{-# OPTIONS --rewriting #-}
module RejPlusZeroNoRule where
-- AccPlusZero without the REWRITE pragma.
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat
postulate +zero : ∀ m → m + zero ≡ m
test : (λ m → m + zero) ≡ (λ m → m)
test = refl
