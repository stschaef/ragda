{-# OPTIONS --allow-incomplete-matches #-}
module AccOptAllowIncompleteReduces where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
f : Nat → Nat
f zero = zero
-- The covered case computes; the missing one is stuck, and equal to itself.
_ : f zero ≡ zero
_ = refl
_ : f 1 ≡ f 1
_ = refl
