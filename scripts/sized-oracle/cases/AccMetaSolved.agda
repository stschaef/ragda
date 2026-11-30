{-# OPTIONS --sized-types #-}
module AccMetaSolved where

open import Agda.Builtin.Size

k : (i : Size) → Size< (↑ i)
k i = _
