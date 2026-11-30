-- `tryReduceNonRecursiveClause` (`Termination/TermCheck.hs:1109-1144`):
-- `~/agda/test/Succeed/TerminationNonExactClause.agda`.  The call `f true`
-- in the first clause reduces, by the *non-recursive* second clause, to
-- `true`, and extracting from the reduct finds no call at all.
module AccReduceNonRecClause where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

f : Bool → Bool
f false = f true
f _     = true

-- The reduct, not the call, is what is extracted: the argument `g false n`
-- is discarded by `g true`'s clause, so no `g → g` call remains.
g : Bool → Nat → Nat
g true  n = 0
g false n = g true (g false n)
