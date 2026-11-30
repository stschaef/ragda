module Lv where
open import Agda.Primitive renaming (lzero to ℓ-zero; _⊔_ to ℓ-max)
open import Agda.Builtin.List

ℓ-maxList : List Level → Level
ℓ-maxList [] = ℓ-zero
ℓ-maxList (x ∷ x₁) = ℓ-max x (ℓ-maxList x₁)
