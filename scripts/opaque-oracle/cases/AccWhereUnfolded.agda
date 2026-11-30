module AccWhereUnfolded where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- `unfolding foo` brings in foo's block, which includes foo's `where`
-- definitions.
opaque
  foo : Nat
  foo = it
    where
    it : Nat
    it = 2

opaque
  unfolding foo
  ok : foo ≡ 2
  ok = refl
