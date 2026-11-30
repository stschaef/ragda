module L where

open import Agda.Builtin.Nat public
open import Agda.Builtin.Equality public

-- L's only block: index 0 of whatever run checks L.
opaque
  f : Nat
  f = 1

  f-is-1 : f ≡ 1
  f-is-1 = refl
