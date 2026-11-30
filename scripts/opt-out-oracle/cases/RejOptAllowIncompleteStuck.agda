{-# OPTIONS --allow-incomplete-matches #-}
module RejOptAllowIncompleteStuck where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
f : Nat → Nat
f zero = zero
-- The missing case does not reduce.
_ : f 1 ≡ zero
_ = refl
