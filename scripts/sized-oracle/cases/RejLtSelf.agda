{-# OPTIONS --sized-types #-}
module RejLtSelf where

open import Agda.Builtin.Size

f : (i : Size) → Size< i
f i = i
