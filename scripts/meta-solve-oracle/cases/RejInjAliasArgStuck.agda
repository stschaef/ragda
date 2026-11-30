module RejInjAliasArgStuck where

open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Equality

data R : Set where
  inc : Nat → R

data NZ : R → Set where
  nz : ∀ {x} → NZ x

_*_ : R → R → R
inc x * inc y = inc (x + y)

inv : (x : R) ⦃ p : NZ x ⦄ → R
inv (inc x) ⦃ nz ⦄ = inc x

_/_ : (x y : R) ⦃ p : NZ y ⦄ → R
inc x / inc y = inc x * inv (inc y)

postulate
  def : ∀ {x y} ⦃ p : NZ y ⦄ → (x / y) ≡ (x * inv y)
  invr : {x : R} {p : NZ x} → (x * inv x ⦃ p ⦄) ≡ inc 1
  trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z

self : ∀ {x} ⦃ p : NZ x ⦄ → (x / x) ≡ inc 1
self {x} = trans def invr
