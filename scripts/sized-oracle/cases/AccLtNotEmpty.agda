{-# OPTIONS --sized-types #-}
module AccLtNotEmpty where

open import Agda.Builtin.Size

-- Size< (↑ i) is never empty, so the lambda may bind j : Size< ↑ i.
l : (i : Size) → Size< (↑ i) → Size
l i = λ (j : Size< (↑ i)) → j
