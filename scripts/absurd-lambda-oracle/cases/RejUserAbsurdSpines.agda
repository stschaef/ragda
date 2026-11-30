module RejUserAbsurdSpines where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

data ⊥ : Set where

-- Issue2580's shape: two applications of one user-written absurd function
-- are compared by their spines.
abort : (A : Set) {x : ⊥} → A
abort A {()}

p : (x y : ⊥) → abort Bool {x} ≡ abort Bool {y}
p x y = refl
