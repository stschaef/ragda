module AccUnreachableClause where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

-- The third clause is never used: UnreachableClauses, a benign warning
-- (Coverage.hs:228).  The function still computes by its first two.
f : Bool → Bool
f true  = false
f false = true
f true  = true

_ : f true ≡ false
_ = refl
