{-# OPTIONS --safe #-}
module RejSafeNonTerminating where

data Bool : Set where
  true false : Bool

{-# NON_TERMINATING #-}
f : Bool → Bool
f x = f x
