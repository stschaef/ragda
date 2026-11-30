-- A plain module is unaffected by the preload.
module AccPrimPlainNat where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data N : Set where
  ze : N
  su : N → N
t : 2 + 2 ≡ 4
t = refl
