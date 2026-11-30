-- As AccAbsurdInstancePatSyn with no instance of `0 ≡ 1` in scope: the
-- instance meta has no candidate and agda rejects.
module RejAbsurdInstancePatSynNoCandidate where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data D : Set where
  c : {{ i : 0 ≡ 1 }} → D

pattern ff = c {{ () }}

bad : D
bad = ff
