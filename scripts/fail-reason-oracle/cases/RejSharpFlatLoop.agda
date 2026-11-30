{-# OPTIONS --guardedness #-}
module RejSharpFlatLoop where
-- tag: TerminationIssue
-- `♯ ♭ bad` is not productive: the ♯-translation makes it `bad = c`,
-- `♭ c = ♭ bad`, and the call to `bad` under `♭` is not guarded.  Elaborated
-- as the bare constructor, `♯` would guard it, and `♭ bad : ⊥`.

open import Agda.Builtin.Coinduction

data ⊥ : Set where

bad : ∞ ⊥
bad = ♯ ♭ bad

false : ⊥
false = ♭ bad
