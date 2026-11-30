{-# OPTIONS --guarded #-}
-- A where-function's own argument is bound after the outer tick, so applying
-- it to that tick refers to a future variable.
module RejTickWhere where

open import LibTick

join : {A : Set} → ▹ ▹ A → ▹ A
join x t = go (x t)
  where
  go : _ → _
  go y = y t
