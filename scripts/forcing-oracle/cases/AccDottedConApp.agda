-- Succeed/ForcedConstructorPattern: `.(pair x) y` is `distributeDots`'d
-- (ConcreteToAbstract.hs:3973) to `(.pair .x) y`, a lazy constructor
-- pattern applied to `.x` and `y`.
module AccDottedConApp where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data _×_ (A B : Set) : Set where
  pair : A → B → A × B

test : (p q : Nat × Nat) → p ≡ q → Nat
test (.(pair x) y) (pair x .y) refl = x

check : test (pair 1 2) (pair 1 2) refl ≡ 1
check = refl
