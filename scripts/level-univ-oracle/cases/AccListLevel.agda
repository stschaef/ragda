module AccListLevel where

open import Agda.Primitive
open import Agda.Builtin.List

T : Set
T = List Level

max : List Level → Level
max [] = lzero
max (x ∷ xs) = x ⊔ max xs
