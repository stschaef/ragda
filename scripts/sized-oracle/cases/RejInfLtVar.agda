{-# OPTIONS --sized-types #-}
module RejInfLtVar where

open import Agda.Builtin.Size

w : (i : Size) → Size< i
w i = ∞
