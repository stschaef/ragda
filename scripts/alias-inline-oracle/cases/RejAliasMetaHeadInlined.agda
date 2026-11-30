{-# OPTIONS --auto-inline #-}
-- The twin of AccAliasMetaHeadNotInlined: claiming `m` was inlined is false.
module RejAliasMetaHeadInlined where

open import AliasInlineBase

f : Nat → Nat → Nat
f x y = m
  where
  m : ⟨ x ⟩
  m = g x

test : headIs f g ≡ true
test = refl
