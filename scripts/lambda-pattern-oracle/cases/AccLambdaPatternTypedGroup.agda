module AccLambdaPatternTypedGroup where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

f : Σ Nat (λ _ → Nat) → Σ Nat (λ _ → Nat) → Nat
f = λ ((a , _) (_ , d) : Σ Nat (λ _ → Nat)) → a + d

t : f (1 , 10) (100 , 2) ≡ 3
t = refl
