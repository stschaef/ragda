module RejCopyNoUnfolding where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

module M (A : Set) where
  opaque
    two : Nat
    two = 2

module N = M Nat

leak : N.two ≡ 2
leak = refl
