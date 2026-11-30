module RejImportRenamedAway where

-- A renaming on a non-opening import removes the old name from the alias's
-- exports (agda: NotInScope N₁.Nat): the restriction of the import's own
-- copy must survive the merge into the module map.
import Agda.Builtin.Nat as N₁ renaming (Nat to A)

f : N₁.Nat → N₁.Nat
f x = x
