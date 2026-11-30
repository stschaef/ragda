module RejLetRefutable where

-- A let pattern on a type with two constructors is refutable: agda reports
-- ShouldBeRecordPattern.  Accepting it would make `f false` reduce to a
-- value bound by a match that cannot succeed.

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

data Two : Set where
  one : Nat → Two
  two : Two

get : Two → Nat
get t = let (one n) = t in n

test : get (one 3) ≡ 3
test = refl
