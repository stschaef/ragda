{-# OPTIONS --cubical-compatible --sized-types #-}
-- A sized family under --cubical-compatible is still positivity checked.
module RejSizedCubicalNonPos where
open import Agda.Builtin.Size
data ⊥ : Set where
data Bad : Size → Set where
  c : ∀ {i} → (Bad i → ⊥) → Bad (↑ i)
