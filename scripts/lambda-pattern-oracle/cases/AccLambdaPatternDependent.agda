module AccLambdaPatternDependent where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

f : Σ Nat (λ n → n ≡ n) → Nat
f = λ (n , p) → n

t : f (5 , refl) ≡ 5
t = refl
