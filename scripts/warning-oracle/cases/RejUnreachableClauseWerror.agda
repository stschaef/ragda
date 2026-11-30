{-# OPTIONS --warning=error #-}
module RejUnreachableClauseWerror where

open import Agda.Builtin.Bool

-- Under -Werror the benign UnreachableClauses is fatal
-- (TypeChecking/Warnings.hs:152, `if wError && enabled`).
f : Bool → Bool
f true  = false
f false = true
f true  = true
