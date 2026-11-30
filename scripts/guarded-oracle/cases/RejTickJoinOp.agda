{-# OPTIONS --guarded #-}
-- A tick used twice through an infix operator whose second argument is a
-- lock: the head constraint must be checked on the operator application too.
module RejTickJoinOp where

open import LibTick

join : {A : Set} → ▹ ▹ A → ▹ A
join x t = x $$ t $$ t
