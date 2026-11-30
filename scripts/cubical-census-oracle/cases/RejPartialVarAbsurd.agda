{-# OPTIONS --cubical #-}
module RejPartialVarAbsurd where

open import Agda.Primitive
open import Agda.Primitive.Cubical

sysV : (i : I) → Partial i Set₁
sysV i = λ { () }
