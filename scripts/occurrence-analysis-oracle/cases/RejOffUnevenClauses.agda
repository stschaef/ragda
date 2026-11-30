{-# OPTIONS --no-occurrence-analysis #-}
module RejOffUnevenClauses where

open import Agda.Builtin.Bool

-- The first clause matches one argument, the second two.
G : Bool → Set → Set
G true      = λ A → A
G false A   = A

data D : Set where
  c : (b : Bool) → G b D → D

