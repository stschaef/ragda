module AccLetPatSyn where

-- A pattern synonym in a let pattern is expanded first (Rules/Term.hs:2018).

open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

pattern pair a b = a , b

second : Σ Nat (λ _ → Nat) → Nat
second p = let (pair x y) = p in y

t : second (pair 1 9) ≡ 9
t = refl
