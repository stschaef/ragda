module AccUnderscoreInGenSolution where

open import Agda.Builtin.Nat

data Vec (A : Set) : Nat → Set where

variable
  B  : Set
  x  : B
  n  : Nat
  xs : Vec B n

postulate
  IsHead : B → Vec B (suc n) → Set

foo : IsHead {n = _} x xs → Nat
foo h = 0

check-foo : {B : Set} {x : B} {n : Nat} {xs : Vec B (suc n)} → IsHead x xs → Nat
check-foo = foo

bar : (X : Set) → IsHead x xs → Nat
bar X h = 0

check-bar : {B : Set} {x : B} {n : Nat} {xs : Vec B (suc n)} → (X : Set) → IsHead x xs → Nat
check-bar = bar
