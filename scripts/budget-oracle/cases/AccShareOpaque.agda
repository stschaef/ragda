module AccShareOpaque where
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

-- The machine's sharing tables hold the value a term was evaluated to, and
-- that value depends on what may unfold.  The same pair, taken apart the
-- same way, where `secret` is folded (outside) and where it unfolds (inside
-- an `opaque unfolding` block, and in the block that defines it): each is
-- its own reduction, with its own settings.
k : Σ Nat (λ _ → Nat) → Σ Nat (λ _ → Nat)
k (a , b) = (a + a , b)

g : Nat → Nat → Nat
g e = λ y → e + y

opaque
  secret : Nat
  secret = 5

  inside : fst (k (secret , secret)) + g secret secret ≡ 20
  inside = refl

outside : fst (k (secret , secret)) + g secret secret ≡ (secret + secret) + (secret + secret)
outside = refl

opaque
  unfolding secret

  again : fst (k (secret , secret)) + g secret secret ≡ 20
  again = refl

after : fst (k (secret , secret)) + g secret secret ≡ (secret + secret) + (secret + secret)
after = refl
