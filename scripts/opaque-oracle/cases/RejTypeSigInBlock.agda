module RejTypeSigInBlock where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- Type signatures are not under the block (issue #7856), so a signature
-- cannot rely on its own block's bodies.
opaque
  foo : Nat
  foo = 2

  P : foo ≡ 2 → Set
  P _ = Nat

  x : P refl
  x = zero
