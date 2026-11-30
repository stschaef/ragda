{-# OPTIONS --rewriting #-}
module EC.C where

open import Agda.Builtin.Nat public
open import Agda.Builtin.Equality public
open import Agda.Builtin.Equality.Rewrite public

postulate f : Nat → Nat
