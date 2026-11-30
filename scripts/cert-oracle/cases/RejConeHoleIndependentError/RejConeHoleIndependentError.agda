{-# OPTIONS --rewriting #-}
module RejConeHoleIndependentError where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import HoleLib

-- An error that has nothing to do with the hole.  agda rejects it; ragda
-- cannot tell it from an error the hole caused, so the conservative rule
-- reports 86 for it too (pinned by `ragda-exit`).
bad : zero ≡ suc zero
bad = refl
