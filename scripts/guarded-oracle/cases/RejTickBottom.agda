{-# OPTIONS --guarded #-}
-- The reason the lock check exists: with `▹ A → A` (a tick from nowhere)
-- and a fixpoint on ▹, every type is inhabited.  `force` must be rejected
-- (the later term `x` is bound after the tick argument).
module RejTickBottom where

open import LibTick

data ⊥ : Set where

force : {A : Set} → (@tick t : Tick) → ▹ A → A
force t x = x t
