-- A float primitive on a variable is a neutral term, ACosh/ATanh included.
module AccFloatNeutral where
open import Agda.Builtin.Float
open import Agda.Builtin.Equality

g : (x : Float) → primFloatACosh x ≡ primFloatACosh x
g x = refl

h : (x y : Float) → primFloatPlus x y ≡ primFloatPlus x y
h x y = refl
