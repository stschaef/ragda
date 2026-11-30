{-# OPTIONS --cubical #-}
-- The occurs check's `YesUnfold` pass: `_X = P (refl {x = a} @ i)` under
-- `i`, with `_X` created outside it.  The dimension only survives until
-- `refl` reduces, so the solution is `P a` (upstream's rebuilt term), and
-- `c u` computes to it.
module AccOccursReduct where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

refl : {A : Set} {x : A} → x ≡ x
refl {x = x} _ = x

postulate
  A : Set
  a : A
  P : A → Set
  u : (i : I) → P (refl {x = a} i)

c : {X : Set} → (I → X) → Set
c {X} _ = X

test : c u ≡ P a
test _ = P a
