{-# OPTIONS --sized-types #-}
module AccLtSub where

open import Agda.Builtin.Size

f : (i : Size) → Size< i → Size
f i j = j
