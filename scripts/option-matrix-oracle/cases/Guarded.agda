{-# OPTIONS --guarded #-}
module Guarded where

primitive primLockUniv : Set₁

postulate Tick : primLockUniv

▹_ : Set → Set
▹ A = (@tick x : Tick) → A

next : {A : Set} → A → ▹ A
next a _ = a
