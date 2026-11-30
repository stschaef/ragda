module ClauseAbsurdNoRhs where

-- The twin of ClauseAbsurdRhs: no right-hand sides, no warning.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data ⊥ : Set where

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

infix 4 _≤_

f : ⊥ → Nat
f ()

g : {A : Set} (x : A) → 2 ≤ 1 → x ≡ x → Nat
g {A} x (s≤s ()) refl

_!_ : ⊥ → Nat → Nat
() ! n
