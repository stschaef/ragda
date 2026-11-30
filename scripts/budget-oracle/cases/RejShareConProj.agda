module RejShareConProj where
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

-- The same through a data constructor (no eta) ...
data P : Set where
  mk : Nat → Nat → P

kd : P → P
kd (mk a b) = mk (a + a) b

dd : Nat → P
dd zero = mk 1 1
dd (suc n) = kd (dd n)

p1 : P → Nat
p1 (mk a _) = a

test₁ : p1 (dd 40) ≡ 1099511627776
test₁ = refl

-- ... and through projections of a record value used twice.
kp : Σ Nat (λ _ → Nat) → Σ Nat (λ _ → Nat)
kp s = (fst s + fst s , snd s)

dp : Nat → Σ Nat (λ _ → Nat)
dp zero = (1 , 1)
dp (suc n) = kp (dp n)

test₂ : fst (dp 40) ≡ 1099511627775
test₂ = refl

