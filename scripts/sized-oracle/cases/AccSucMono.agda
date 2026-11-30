{-# OPTIONS --sized-types #-}
module AccSucMono where

open import Agda.Builtin.Size

m : (i : Size) (j : Size< i) → Size< (↑ (↑ i))
m i j = ↑ j
