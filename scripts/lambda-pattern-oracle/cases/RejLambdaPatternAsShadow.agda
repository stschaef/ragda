module RejLambdaPatternAsShadow where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- In the body `p` is the second component, so `p` is not `fst x`.
sh : (x : Σ Nat (λ _ → Nat)) → Σ (Σ Nat (λ _ → Nat)) (x ≡_)
sh = λ (p@(m , p) : Σ Nat (λ _ → Nat)) → (p , refl)
