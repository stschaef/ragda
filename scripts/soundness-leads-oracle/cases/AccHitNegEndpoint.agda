{-# OPTIONS --cubical #-}
module AccHitNegEndpoint where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool
data I2 : Set where
  l r : I2
  seg : l ≡ r
g : I2 → I2
g l = r
g r = l
g (seg i) = seg (primINeg i)
pin : g (seg i0) ≡ r
pin = λ _ → r
