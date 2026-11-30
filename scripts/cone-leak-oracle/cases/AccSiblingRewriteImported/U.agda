{-# OPTIONS --rewriting #-}
module U where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import F
open import R
t : f 0 ≡ 5
t = refl
