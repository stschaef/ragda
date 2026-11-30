-- Twin of AccDottedConApp: the dotted head is a function, not a
-- constructor, so `applyAPattern` fails with [InvalidPattern].
module RejDottedDefApp where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data _×_ (A B : Set) : Set where
  pair : A → B → A × B

g : Nat → Nat
g n = n

test : (p q : Nat × Nat) → p ≡ q → Set₁
test (.(g x) y) (pair x .y) refl = Set
