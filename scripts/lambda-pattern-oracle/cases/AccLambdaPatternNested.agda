module AccLambdaPatternNested where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

f : Σ Nat (λ _ → Σ Nat (λ _ → Nat)) → Nat
f = λ (_ , (_ , c)) → c

t : f (1 , (2 , 3)) ≡ 3
t = refl
