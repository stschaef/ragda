{-# OPTIONS --double-check #-}
module RejMetasIllTyped where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.List

bad : (n : Nat) → n + 0 ≡ n
bad n = refl
