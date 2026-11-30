module RejNonTermNoReduce where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
{-# NON_TERMINATING #-}
f : Nat → Nat
f zero    = zero
f (suc n) = f (suc n)
_ : f zero ≡ zero
_ = refl
