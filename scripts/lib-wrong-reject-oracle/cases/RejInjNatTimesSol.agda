-- stdlib Data.Nat.Properties *-cancelʳ-≤: `_ + m * suc k = suc k + m * suc k`
-- is solved by inverting _+_, whose variable-headed clause takes the head of
-- the neutral `m * suc k` (a primitive, NATTIMES: stable, isUnstableDef,
-- Injectivity.hs:136).  The solution is checked by refl.
module RejInjNatTimesSol where

open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.Equality

postulate
  P   : ℕ → Set
  use : ∀ a b → P (a + b) → ℕ

t₁ : (k m : ℕ) → P (suc k + m * suc k) → ℕ
t₁ k m p = use _ (m * suc k) p

t₁-sol : (k m : ℕ) (p : P (suc k + m * suc k)) → t₁ k m p ≡ use k (suc (m * suc k)) p
t₁-sol k m p = refl

t₂ : (k m : ℕ) → P (k + m * suc k) → ℕ
t₂ k m p = use _ (m * suc k) p

t₂-sol : (k m : ℕ) (p : P (k + m * suc k)) → t₂ k m p ≡ use k (m * suc k) p
t₂-sol k m p = refl
