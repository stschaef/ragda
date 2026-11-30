module RejPartialNonTerminating where
open import Agda.Builtin.Bool
-- Fail/Issue7266's shape: both warnings are recorded; the termination one
-- has the block's range, which starts at the signature, so it comes first.
f : Bool → Bool → Bool
f true _ = f true true
f false true = true
