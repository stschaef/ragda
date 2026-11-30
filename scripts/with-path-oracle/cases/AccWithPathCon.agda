{-# OPTIONS --cubical #-}
-- `with` under a path-constructor pattern.  `stripConP` reads the
-- constructor's arguments with `telViewPath` (`With.hs:625`), so the interval
-- argument of `seg i` is one of them; and the with-function's clause is
-- checked against the boundary `f true seg i0 = f true base0` (`telePiPath_`).
-- `Cubical.HITs.FiniteMultiset.Properties`'s `remove1 a (comm x y xs i)`.
module AccWithPathCon where

open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool

data Seg : Set where
  base0 base1 : Seg
  seg : base0 ≡ base1

not : Bool → Bool
not true  = false
not false = true

f : Bool → Seg → Seg
f b base0 = base0
f b base1 = base1
f b (seg i) with not b
... | true  = seg i
... | false = seg i

t0 : f true (seg i0) ≡ base0
t0 = λ _ → base0
