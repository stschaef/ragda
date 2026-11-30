module RejLambdaPatternSecondValue where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

f : Σ Nat (λ _ → Bool) → Bool
f = λ (_ , b) → b

t : f (3 , true) ≡ false
t = refl
