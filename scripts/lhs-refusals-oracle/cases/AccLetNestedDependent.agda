module AccLetNestedDependent where

-- Nested record patterns, and a field whose type depends on an earlier one:
-- the let-bound `e` has type `a ≡ a` with `a` itself let-bound.

open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

third : Σ Nat (λ _ → Σ Nat (λ _ → Nat)) → Nat
third p = let (a , (b , c)) = p in c

test : third (1 , (2 , 3)) ≡ 3
test = refl

proof : (p : Σ Nat (λ n → n ≡ n)) → fst p ≡ fst p
proof p = let (a , e) = p in e

sumPair : Σ Nat (λ _ → Nat) → Nat
sumPair p = let (a , b) = p
                c = a + b
            in c + c

test2 : sumPair (2 , 3) ≡ 10
test2 = refl
