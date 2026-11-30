-- ragda-error: SplitInProp
-- The target's sort is a universe at a variable level, not a literal Set.
{-# OPTIONS --prop #-}
module RejPropSplitLevelTarget where

open import Agda.Primitive

data P : Prop where
  a b : P

choose : ∀ {ℓ} {A : Set ℓ} → A → A → P → A
choose x y a = x
choose x y b = y
