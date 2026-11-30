module L where

open import Agda.Builtin.Nat public
open import Agda.Builtin.Equality public

opaque
  f : Nat
  f = 1

  -- In f's block: f unfolds here.
  f-is-1 : f ≡ 1
  f-is-1 = refl

-- A second block that unfolds f: its saturated unfolding set includes f.
opaque
  unfolding f

  h : Nat
  h = f
