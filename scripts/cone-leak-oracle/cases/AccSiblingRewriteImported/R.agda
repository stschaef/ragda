{-# OPTIONS --rewriting #-}
-- A rewrite rule for f, in a module U does not import.
module R where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import F
postulate f0 : f 0 ≡ 5
{-# REWRITE f0 #-}
