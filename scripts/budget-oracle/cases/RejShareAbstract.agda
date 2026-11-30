module RejShareAbstract where
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

-- The same with `abstract`: evaluated unfolded inside the block, then
-- needed outside, where it must stay folded.
k : Σ Nat (λ _ → Nat) → Σ Nat (λ _ → Nat)
k (a , b) = (a + a , b)

abstract
  secret : Nat
  secret = 5

  inside : fst (k (secret , secret)) ≡ 10
  inside = refl

outside : fst (k (secret , secret)) ≡ 10
outside = refl
