module AccLongLoop where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

-- One closed reduction of well over twenty million machine steps in
-- constant live space (2^22 flips of a boolean).  agda has no bound on a
-- single reduction's work; the port used to refuse this at its step
-- budget (exit 86), and before that at its 1 GiB allocation budget.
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

test : flip (pow2 n22) true ≡ true
test = refl
