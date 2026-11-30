{-# OPTIONS --auto-inline #-}
-- The twin of AccPlainSigInlined.
module RejPlainSigNotInlined where

open import AliasInlineBase

f : Nat → Nat → Nat
f x y = m
  where
  m : Nat
  m = g x

test : headIs f g ≡ false
test = refl
