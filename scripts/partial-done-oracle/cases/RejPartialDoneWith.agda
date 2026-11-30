-- ragda-error: UnequalTerms
-- The false twin of AccPartialDoneWith: the right-hand side's second
-- argument is n, not m.
{-# OPTIONS --cubical #-}
module RejPartialDoneWith where

open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat renaming (Nat to ℕ; _<_ to _<ᵇ_)
open import Agda.Builtin.Bool

refl : {A : Set} {x : A} → x ≡ x
refl {x = x} _ = x

singl : {A : Set} (a : A) → Set
singl {A = A} a = Σ A (λ x → a ≡ x)

_UsingEq : {A : Set} (a : A) → singl a
a UsingEq = (a , refl)
infixl 0 _UsingEq

min : ℕ → ℕ → ℕ
min zero m = zero
min (suc n) zero = zero
min (suc n) (suc m) with n <ᵇ m UsingEq
... | false , _ = suc m
... | true  , _ = suc n

c4 : (n m : ℕ) → min (suc (suc n)) (suc (suc m)) ≡ suc (min (suc n) (suc n))
c4 n m with suc n <ᵇ suc m
... | false = refl
... | true  = refl
