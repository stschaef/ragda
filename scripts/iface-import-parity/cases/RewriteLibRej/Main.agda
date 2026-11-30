{-# OPTIONS --rewriting #-}
-- The rule rewrites `f zero`, nothing else.
module Main where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import R
t : f (suc zero) ≡ 5
t = refl
