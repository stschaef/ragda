module RejShareBinderUnder where
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

-- As AccShareBinder's last test with the function's own bound variable
-- taken for the ambient one.
k : Σ Nat (λ _ → Nat) → Σ Nat (λ _ → Nat)
k (a , b) = (a + a , b)

under : Σ Nat (λ _ → Nat) → Nat → Nat
under (a , b) = λ y → (a + y) + b

test : (x : Nat) → (λ (y : Nat) → under (k (y , x)) y) ≡ (λ y → ((y + y) + x) + x)
test x = refl
