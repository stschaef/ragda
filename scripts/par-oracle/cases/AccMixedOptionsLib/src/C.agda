{-# OPTIONS --without-K --guardedness #-}
module C where

open import A

record S : Set where
  coinductive
  field hd : N
