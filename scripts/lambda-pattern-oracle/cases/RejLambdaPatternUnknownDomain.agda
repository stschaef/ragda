module RejLambdaPatternUnknownDomain where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

map : {A B : Set} → (A → B) → A → B
map g x = g x

t : map (λ (a , _) → a) (4 , false) ≡ 4
t = refl
