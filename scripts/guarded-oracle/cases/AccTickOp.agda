{-# OPTIONS --guarded #-}
-- Twin of RejTickJoinOp: one tick, through the operator, is fine.
module AccTickOp where

open import LibTick

ap▹ : {A B : Set} → ▹ (A → B) → ▹ A → ▹ B
ap▹ f x t = (f $$ t) (x $$ t)

get : {A : Set} → R A → ▹ A
get r t = fld r t

get' : {A : Set} → R A → ▹ A
get' r t = r .fld t
