module Main where
open import B

-- Literals and `_+_` reduce only if the BUILTIN bindings travelled with `B`.
t : 1000 + 2000 ≡ 3000
t = refl
