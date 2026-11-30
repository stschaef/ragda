module AccLambdaPatternAsShadow where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- test/Succeed/AsInTele's `shadowing`, as a typed lambda: `p` is the first
-- pair's second component, `m` the second pair.
sh : (x y : Σ Nat (λ _ → Nat)) → Σ (Σ Nat (snd x ≡_)) (λ _ → Σ _ (y ≡_))
sh = λ (p@(m , p) m@(r , s) : Σ Nat (λ _ → Nat)) → (p , refl) , (m , refl)
