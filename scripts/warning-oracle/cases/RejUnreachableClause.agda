module RejUnreachableClause where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

-- The twin of AccUnreachableClause: the unreachable third clause must not be
-- the one that computes.
f : Bool → Bool
f true  = false
f false = true
f true  = true

_ : f true ≡ true
_ = refl
