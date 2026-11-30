{-# OPTIONS --sized-types #-}
module AccBoundTrans where

open import Agda.Builtin.Size

t : (i : Size) (j : Size< i) (k : Size< j) → Size< i
t i j k = k
