-- As AccPartialDoneWith, but the partially applied function takes two
-- explicit arguments before the missing interval one and returns the
-- second, so the lambda's body depends on the substitution's order.
{-# OPTIONS --cubical #-}
module AccPartialDoneTwoArgs where

open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat renaming (Nat to ℕ; _<_ to _<ᵇ_)
open import Agda.Builtin.Bool

data ⊤ : Set where
  tt : ⊤

pr : {A : Set} (x : ⊤) (y : A) → y ≡ y
pr x y _ = y

refl : {A : Set} {x : A} → x ≡ x
refl {x = x} = pr tt x

singl : {A : Set} (a : A) → Set
singl {A = A} a = Σ A (λ x → a ≡ x)

_UsingEq : {A : Set} (a : A) → singl a
a UsingEq = (a , pr tt a)
infixl 0 _UsingEq

min : ℕ → ℕ → ℕ
min zero m = zero
min (suc n) zero = zero
min (suc n) (suc m) with n <ᵇ m UsingEq
... | false , _ = suc m
... | true  , _ = suc n

c4 : (n m : ℕ) → min (suc (suc n)) (suc (suc m)) ≡ suc (min (suc n) (suc m))
c4 n m with suc n <ᵇ suc m
... | false = refl
... | true  = refl
