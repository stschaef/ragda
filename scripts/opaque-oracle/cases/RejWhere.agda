module RejWhere where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- A `where` definition of an opaque function belongs to the block.
opaque
  foo : Nat
  foo = it
    where
    it : Nat
    it = 2

leak : foo ≡ 2
leak = refl
