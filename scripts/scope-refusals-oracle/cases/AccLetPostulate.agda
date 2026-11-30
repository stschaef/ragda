module AccLetPostulate where
open import Agda.Builtin.Nat
f : Set → Nat
f A = let postulate x : A
      in 1
