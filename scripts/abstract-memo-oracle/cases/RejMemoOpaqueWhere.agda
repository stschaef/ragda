-- whnf memo vs the opaque unfolding set, within one declaration.
module RejMemoOpaqueWhere where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

opaque
  f : Nat
  f = 3

q : f ≡ 3
q = refl
  where
  opaque
    unfolding f
    r : f ≡ 3
    r = refl
