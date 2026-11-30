{-# OPTIONS --sized-types #-}
module RejMaxAbove where

open import Agda.Builtin.Size

mx : (i j : Size) → Size< (i ⊔ˢ j)
mx i j = ↑ j
