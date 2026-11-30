module AccLambdaPatternPair where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

f : Σ Nat (λ _ → Bool) → Nat
f = λ (a , _) → a

t : f (3 , true) ≡ 3
t = refl
