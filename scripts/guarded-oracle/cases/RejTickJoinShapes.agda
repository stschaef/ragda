{-# OPTIONS --guarded #-}
-- A tick used twice, in a lambda rather than a clause.
module RejTickJoinShapes where

open import LibTick

join : {A : Set} → ▹ ▹ A → ▹ A
join x = λ t → x t t
