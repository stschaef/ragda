{-# OPTIONS --rewriting #-}
module Lib.Rw where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Lib.RwBase

postulate
  f-zero : f ≡ zero

{-# REWRITE f-zero #-}
