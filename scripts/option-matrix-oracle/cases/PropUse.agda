{-# OPTIONS --prop #-}
module PropUse where

data ⊥ : Prop where

record ⊤ : Prop where

absurd : {A : Set} → ⊥ → A
absurd ()
