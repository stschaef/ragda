-- primForce fires on a non-neutral whnf: a constructor, a literal, a lambda,
-- a datatype; primForceLemma is then refl.
module AccForceWhnf where
open import Agda.Builtin.Strict
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

t1 : primForce zero suc ≡ suc zero
t1 = refl

t2 : primForce 3 (λ n → n + n) ≡ 6
t2 = refl

t3 : primForceLemma {B = λ _ → Nat} (suc zero) suc ≡ refl
t3 = refl

t4 : primForce (λ (n : Nat) → n) (λ g → g 2) ≡ 2
t4 = refl

t5 : primForce Nat (λ X → X → X) ≡ (Nat → Nat)
t5 = refl
