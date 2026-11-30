{-# OPTIONS --exact-split --warning=error #-}
module RejExactSplitWerror where

open import Agda.Builtin.Bool

-- The second clause is not a definitional equality (it needs `x` split):
-- CoverageNoExactSplit, enabled by --exact-split and fatal under -Werror.
-- This build could not raise it before, and refused with 86; a version that
-- ran the checker under -Werror and accepted a run with no promoted warning
-- would have exited 0 here.
and : Bool → Bool → Bool
and true  y = y
and x false = false
and false true = false
