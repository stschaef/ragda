{-# OPTIONS --cubical #-}
module RejPartialNegAbsurd where

open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primINeg to ~_; primIMax to _∨_)

sysV : (i : I) → Partial (i ∨ ~ i) Set₁
sysV i = λ { () }
