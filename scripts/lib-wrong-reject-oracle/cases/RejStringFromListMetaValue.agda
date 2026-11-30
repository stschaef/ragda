-- `primStringFromList (_c ∷ cs)` with an element that does not decode is
-- *not blocked* upstream: `FromTerm [a]` wraps the failed element as
-- `notReduced` (Primitive.hs:403), and reducePrimitive's mredToBlocked
-- drops its blocker.  Conversion then compares the two applications
-- structurally and solves `_c := ' '`.  ragda kept the element's blocker and
-- postponed for good (stdlib Text.Pretty.Core, `String.length-replicate l`,
-- [UnsolvedConstraints]).
module RejStringFromListMetaValue where

open import Agda.Builtin.Nat
open import Agda.Builtin.Char
open import Agda.Builtin.List
open import Agda.Builtin.String

rep : Nat → Char → List Char
rep zero    c = []
rep (suc n) c = c ∷ rep n c

postulate
  P  : String → Set
  lr : ∀ n {c : Char} → P (primStringFromList (c ∷ rep n c))

f : (n : Nat) → P (primStringFromList ('a' ∷ rep n ' '))
f n = lr n
