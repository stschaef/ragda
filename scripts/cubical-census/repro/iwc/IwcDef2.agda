{-# OPTIONS --cubical #-}
module IwcDef2 where
open import Agda.Primitive

postulate F : ∀ {a b} → Set a → Set b → Set (a ⊔ b)
