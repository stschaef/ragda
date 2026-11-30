module AccCopyUnfolding where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

module M (A : Set) where
  opaque
    two : Nat
    two = 2

module N = M Nat

-- `unfolding N.two` names a copy; saturation canonicalises it to M.two.
opaque
  unfolding N.two
  ok : N.two ≡ 2
  ok = refl
