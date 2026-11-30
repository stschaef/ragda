{-# OPTIONS --sized-types #-}
module RejSucLt where

open import Agda.Builtin.Size

s : (i : Size) (j : Size< i) → Size< i
s i j = ↑ j
