module C where
open import D

thrice : Colour → Colour
thrice c = next (next (next c))
