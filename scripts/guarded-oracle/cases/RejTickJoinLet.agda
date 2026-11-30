{-# OPTIONS --guarded #-}
-- A tick used twice through a let-bound name: `y` stands for `x t`.
module RejTickJoinLet where

open import LibTick

join : {A : Set} → ▹ ▹ A → ▹ A
join x t = let y = x t in y t
