-- whnf memo vs the opaque unfolding set: `f` unfolded under `unfolding f`
-- must not be served back unfolded outside that block.
module RejMemoOpaqueSeq where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

opaque
  f : Nat
  f = 3

opaque
  unfolding f
  p : f ≡ 3
  p = refl

q : f ≡ 3
q = refl
