{-# OPTIONS --safe #-}
module RejPolaritySafe where
data Bool : Set where
  true false : Bool
F : Set → Set
F A = A
{-# POLARITY F ++ #-}
