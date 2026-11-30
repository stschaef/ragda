module AccSolutionSortFun where
open import Agda.Builtin.Nat
postulate
  P : Set → Set
  q : (A : Set) → A → P A
  v : (n : Nat) → Nat
x : P _
x = q _ v
