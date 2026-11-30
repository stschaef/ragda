module D where
open import Agda.Builtin.Nat public
open import Agda.Builtin.Equality public

data Colour : Set where
  red green blue : Colour

next : Colour → Colour
next red   = green
next green = blue
next blue  = red
