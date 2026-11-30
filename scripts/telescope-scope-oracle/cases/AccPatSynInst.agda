module AccPatSynInst where

-- test/Succeed/PatternSynVarInstance, with a value check.
open import Agda.Builtin.Equality

data D : Set where
  z : D
  c : {{D}} → D

pattern p {{d}} = c {{d}}

f : D → D
f (p {{d = x}}) = x
f z = z

t : f (c {{z}}) ≡ z
t = refl
