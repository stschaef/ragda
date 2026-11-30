{-# OPTIONS --cubical #-}
-- The with-expression mentions the interval variable, so `i` lands in Δ₁ and
-- the boundary is the second `telePiPath_`'s (`With.hs:165`, `bndry'`): the
-- endpoints are constant in the with-argument (`teleNoAbs wtel`).
module AccWithPathDelta1 where

open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool

f : (b : Bool) (p : b ≡ b) → b ≡ b
f b p i with p i
... | true  = b
... | false = b

end0 : (b : Bool) (p : b ≡ b) → f b p i0 ≡ b
end0 b p = λ _ → b

-- A constructor pattern beside the interval variable.
g : (b : Bool) (p : b ≡ b) → b ≡ b
g true  p i with p i
... | true  = true
... | false = true
g false p i = false
