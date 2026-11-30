{-# OPTIONS --cubical #-}
module IwcDef where
open import Agda.Primitive

postulate isEquiv : ∀ {a b} {A : Set a} {B : Set b} → (A → B) → Set (a ⊔ b)
