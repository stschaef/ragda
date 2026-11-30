module RejLongLoop where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

-- AccLongLoop stating the wrong value (2^22 flips of `true` are `true`).
data N : Set where
  z : N
  s : N → N

double : N → N
double z = z
double (s n) = s (s (double n))

pow2 : N → N
pow2 z = s z
pow2 (s n) = double (pow2 n)

flip : N → Bool → Bool
flip z b = b
flip (s n) true = flip n false
flip (s n) false = flip n true

n22 : N
n22 = s (s (s (s (s (s (s (s (s (s (s (s (s (s (s (s (s (s (s (s (s (s z)))))))))))))))))))))

test : flip (pow2 n22) true ≡ false
test = refl
