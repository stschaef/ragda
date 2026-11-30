module B where
open import Agda.Builtin.Nat public
open import Agda.Builtin.Equality public

double : Nat → Nat
double zero = zero
double (suc n) = suc (suc (double n))

module M (k : Nat) where
  addk : Nat → Nat
  addk n = n + k
