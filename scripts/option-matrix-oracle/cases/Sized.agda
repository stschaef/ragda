{-# OPTIONS --sized-types #-}
module Sized where

open import Agda.Builtin.Size

data Nat {i : Size} : Set where
  zero : Nat {i}
  suc  : {j : Size< i} → Nat {j} → Nat {i}

pred : {i : Size} → Nat {i} → Nat {i}
pred zero    = zero
pred (suc n) = n
