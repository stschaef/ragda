module RejCoverList where

open import Agda.Builtin.List
open import Agda.Builtin.Char

test : List Char → Char
test []         = 'a'
test ('a' ∷ []) = 'b'
