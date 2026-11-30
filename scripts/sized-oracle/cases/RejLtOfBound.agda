{-# OPTIONS --sized-types #-}
module RejLtOfBound where

open import Agda.Builtin.Size

g : (i : Size) (j : Size< i) → Size< j
g i j = j
