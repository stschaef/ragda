{-# OPTIONS --sized-types #-}
module RejBoundTransWrong where

open import Agda.Builtin.Size

t : (i : Size) (j : Size< i) (k : Size< j) → Size< k
t i j k = j
