module B where
open import D public

twice : Colour → Colour
twice c = next (next c)
