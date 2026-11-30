module RejShareBinder where
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

-- As AccShareBinder with the bound variable and the ambient one exchanged
-- on the right: equal only if the two were confused.
k : Σ Nat (λ _ → Nat) → Σ Nat (λ _ → Nat)
k (a , b) = (a + a , b)

test : (x : Nat) → (λ (y : Nat) → fst (k (k (y , x))) + snd (k (k (x , y))))
                 ≡ (λ y → ((x + x) + (x + x)) + x)
test x = refl
