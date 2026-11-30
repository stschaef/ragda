{-# OPTIONS --warning=error -WnoUnreachableClauses #-}
module AccUnreachableClauseWnoerror where

open import Agda.Builtin.Bool

-- The twin of RejUnreachableClauseWerror: a disabled warning is not
-- promoted.  (ragda still refuses this run with exit 86 -- -Werror over a
-- benign enabled set cannot be certified clean -- so this row is listed as a
-- known over-rejection.)
f : Bool → Bool
f true  = false
f false = true
f true  = true
