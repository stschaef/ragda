module RejSolutionSortDependentPi where
open import Agda.Primitive
open import Agda.Builtin.Nat
postulate
  f : Nat → Level
  P : Set → Set
  q : (A : Set) → A → P A
  v : (n : Nat) → Set (f n)
x : P _
x = q _ v
