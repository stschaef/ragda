module AccLevelEq where

open import Agda.Primitive
open import Agda.Builtin.Equality

x : lsuc lzero ≡ lsuc lzero
x = refl
