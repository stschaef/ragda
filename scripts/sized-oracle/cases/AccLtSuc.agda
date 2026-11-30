{-# OPTIONS --sized-types #-}
module AccLtSuc where

open import Agda.Builtin.Size

g : (i : Size) (j : Size< i) → Size< (↑ i)
g i j = j
