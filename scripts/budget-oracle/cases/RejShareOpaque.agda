module RejShareOpaque where
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

-- As AccShareOpaque, asking outside the block for the value `secret` has
-- only inside it, after the same terms were evaluated unfolded.
k : Σ Nat (λ _ → Nat) → Σ Nat (λ _ → Nat)
k (a , b) = (a + a , b)

g : Nat → Nat → Nat
g e = λ y → e + y

opaque
  secret : Nat
  secret = 5

  inside : fst (k (secret , secret)) + g secret secret ≡ 20
  inside = refl

outside : fst (k (secret , secret)) + g secret secret ≡ 20
outside = refl
