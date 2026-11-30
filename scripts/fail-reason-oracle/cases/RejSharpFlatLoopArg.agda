{-# OPTIONS --guardedness #-}
module RejSharpFlatLoopArg where
-- tag: TerminationIssue
-- The same unproductive shape with an argument in the context, so the
-- generated definition is lambda-lifted over `x`.

open import Agda.Builtin.Coinduction

data ⊥ : Set where

loop : ∞ ⊥ → ∞ ⊥
loop x = ♯ ♭ (loop x)
