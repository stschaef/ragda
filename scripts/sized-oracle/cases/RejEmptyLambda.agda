{-# OPTIONS --sized-types #-}
module RejEmptyLambda where

open import Agda.Builtin.Size

-- Size< i may be empty: EmptyTypeOfSizes (Rules/Term.hs:623).
l : (i : Size) → Size< i → Size
l i = λ (j : Size< i) → j
