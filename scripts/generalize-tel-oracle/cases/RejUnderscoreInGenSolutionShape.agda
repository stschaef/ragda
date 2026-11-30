module RejUnderscoreInGenSolutionShape where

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

check-foo : {B : Set} {x : B} {n : Nat} {xs : Vec B n} → IsHead x xs → Nat
check-foo = foo
