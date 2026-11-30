{-# OPTIONS --cubical #-}
-- `_q Γ @ i = p @ i`: the implicit path is solved by its applications,
-- its endpoints `_x`, `_y` by the boundary.
module AccPathMeta where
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

-- The boundary fixed `_x := a`, so `f u` computes to `a`.
test : f u ≡ a
test _ = a
