module Main where

-- Warm loading of the builtin library.  Every module listed in
-- `expect-loaded` beside this file must be answered out of its interface in
-- the warm run (iface-import-parity.sh's FAIL(importable)).  An image the
-- writer marks "not importable" (a metavariable left in it, for instance)
-- is silently re-checked from source by every importer: no verdict changes,
-- so the parity rows alone never notice, but every run pays for it.  That
-- is how 27ef8c0a's funInv/primInv serialisation made Agda.Builtin.Nat
-- unimportable (the inversion maps' clauses were not instantiated).
open import Agda.Primitive
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Unit
open import Agda.Builtin.Sigma
open import Agda.Builtin.List
open import Agda.Builtin.Maybe
open import Agda.Builtin.Char
open import Agda.Builtin.String
open import Agda.Builtin.Int
open import Agda.Builtin.Word
open import Agda.Builtin.Float

-- Something that runs a builtin's reduction (`_+_`, `_==_`) on loaded
-- definitions.
check : (2 + 3 == 5) ≡ true
check = refl
