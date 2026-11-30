module AccShareEtaMatch where
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

-- A function matching on a pair (an eta record) that uses a field twice.
-- With sharing this is linear in n; evaluating the scrutinee once per use
-- is exponential.
k : Σ Nat (λ _ → Nat) → Σ Nat (λ _ → Nat)
k (a , b) = (a + a , b)

d : Nat → Σ Nat (λ _ → Nat)
d zero = (1 , 1)
d (suc n) = k (d n)

test : fst (d 40) ≡ 1099511627776
test = refl
