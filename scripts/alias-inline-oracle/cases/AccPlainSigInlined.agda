{-# OPTIONS --auto-inline #-}
-- Control: with a plain signature `m : Nat` the helper is an ordinary
-- definition, `autoInline` marks it (`g x` uses `x` once, `y` not at all),
-- and `f`'s body is `g x`.
module AccPlainSigInlined where

open import AliasInlineBase

f : Nat → Nat → Nat
f x y = m
  where
  m : Nat
  m = g x

test : headIs f g ≡ true
test = refl
