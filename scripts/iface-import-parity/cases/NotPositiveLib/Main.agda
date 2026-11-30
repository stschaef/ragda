module Main where

open import Lib

bad : Bad → ⊥
bad (c f) = f (c f)

absurd : ⊥
absurd = bad (c bad)
