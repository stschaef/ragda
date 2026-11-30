{-# OPTIONS --cubical #-}
-- `_x` must come out as `a`; claiming it computes to `b` is a wrong accept
-- if the boundary is dropped or its endpoints are swapped.
module RejPathMetaEndpointValue where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

postulate
  A : Set
  a b : A
  p : a ≡ b
  P : A → Set
  u : (i : I) → P (p i)

f : {x y : A} {q : x ≡ y} → ((i : I) → P (q i)) → A
f {x = x} _ = x

test : f u ≡ b
test _ = b
