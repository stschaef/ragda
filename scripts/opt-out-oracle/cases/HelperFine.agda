module HelperFine where
open import Agda.Builtin.Nat
f : Nat → Nat
f zero = zero
f (suc n) = f n
