-- whnf memo vs the opaque unfolding set, the other way, also within one
-- declaration: `q`'s type meets `f` stuck, its `where` block unfolds it.
module AccMemoOpaqueReverse where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

opaque
  f : Nat
  f = 3

h : f ≡ f
h = refl

opaque
  unfolding f
  p : f ≡ 3
  p = refl

q : f ≡ f
q = refl
  where
  opaque
    unfolding f
    r : f ≡ 3
    r = refl
