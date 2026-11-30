{-# OPTIONS --sized-types #-}
module RejMetaUnsolvable where

open import Agda.Builtin.Size

k : (i : Size) → Size< i
k i = _
