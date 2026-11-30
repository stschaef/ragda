{-# OPTIONS --rewriting #-}
module Main where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import R
t : f zero ≡ 5
t = refl
